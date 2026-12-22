from __future__ import annotations

from pathlib import Path

import torch
import torch.nn as nn
from huggingface_hub import PyTorchModelHubMixin


def _matmul(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
    return torch.matmul(a, b)


def _ib_ib_bj_to_ij(
    parent_flow: torch.Tensor,
    parent_prob: torch.Tensor,
    child_prob: torch.Tensor,
) -> torch.Tensor:
    ll = torch.amax(child_prob, dim=-1)
    parent_prob = torch.exp(parent_prob - ll[None, :])
    child_prob = torch.exp(child_prob - ll[:, None])

    ratio = parent_flow / parent_prob
    ratio[parent_prob == 0.0] = 0.0
    return torch.matmul(ratio, child_prob)


class HMM(nn.Module, PyTorchModelHubMixin):
    _REQUIRED_HUB_CONFIG_KEYS = ("hidden_states", "vocab_size", "eos_token_id")

    def __init__(
        self,
        hidden_states: int,
        vocab_size: int,
        eos_token_id: int,
        *,
        parameter_dtype: torch.dtype | None = None,
    ):
        super().__init__()

        dtype = parameter_dtype or torch.get_default_dtype()
        alpha_exp = torch.softmax(
            torch.randn(hidden_states, hidden_states, dtype=dtype),
            dim=1,
        )
        beta = torch.log_softmax(
            torch.randn(hidden_states, vocab_size, dtype=dtype),
            dim=1,
        )
        gamma = torch.log_softmax(torch.randn(hidden_states, dtype=dtype), dim=0)

        self.alpha_exp = nn.Parameter(alpha_exp, requires_grad=False)
        self.beta = nn.Parameter(beta, requires_grad=False)
        self.gamma = nn.Parameter(gamma, requires_grad=False)

        self.hidden_states = hidden_states
        self.vocab_size = vocab_size
        self.eos_token_id = eos_token_id

    @classmethod
    def _from_pretrained(
        cls,
        *,
        model_id: str,
        revision: str | None,
        cache_dir: str | Path | None,
        force_download: bool,
        local_files_only: bool,
        token: str | bool | None,
        map_location: str = "cpu",
        strict: bool = False,
        **model_kwargs,
    ) -> HMM:
        missing = [
            key for key in cls._REQUIRED_HUB_CONFIG_KEYS if key not in model_kwargs
        ]
        if missing:
            missing_list = ", ".join(missing)
            auth_hint = (
                " token=False disables authentication; use token=True (or omit "
                "token) after `hf auth login` for a private repository."
                if token is False
                else " Authenticate first if this is a private repository."
            )
            raise ValueError(
                f"Cannot load HMM from {model_id!r}: missing required model "
                f"configuration values: {missing_list}. Ensure config.json is "
                "stored alongside the weights, or pass these values explicitly."
                f"{auth_hint}"
            )

        return super()._from_pretrained(
            model_id=model_id,
            revision=revision,
            cache_dir=cache_dir,
            force_download=force_download,
            local_files_only=local_files_only,
            token=token,
            map_location=map_location,
            strict=strict,
            **model_kwargs,
        )

    @classmethod
    def _load_as_safetensor(
        cls,
        model: HMM,
        model_file: str,
        map_location: str,
        strict: bool,
    ) -> HMM:
        from safetensors.torch import load_file

        state_dict = load_file(model_file, device=str(map_location))
        model.load_state_dict(state_dict, strict=strict, assign=True)
        model.eval()
        return model

    @classmethod
    def _load_as_pickle(
        cls,
        model: HMM,
        model_file: str,
        map_location: str,
        strict: bool,
    ) -> HMM:
        state_dict = torch.load(
            model_file,
            map_location=torch.device(map_location),
            weights_only=True,
        )
        model.load_state_dict(state_dict, strict=strict, assign=True)
        model.eval()
        return model

    def update_params(
        self,
        alpha_exp: torch.Tensor,
        beta: torch.Tensor,
        gamma: torch.Tensor,
    ) -> None:
        self.alpha_exp.data = alpha_exp
        self.beta.data = beta
        self.gamma.data = gamma

    def forward(self, input_ids: torch.Tensor):
        device = self.alpha_exp.device
        dtype = self.alpha_exp.dtype
        alpha_exp = self.alpha_exp
        beta = self.beta
        gamma_exp = torch.softmax(self.gamma, dim=0)
        hidden_states = self.hidden_states
        batch_size, seq_len = input_ids.shape
        if seq_len <= 0:
            raise ValueError("HMM sequences must contain at least one observation")

        input_ids_t = torch.permute(input_ids, (1, 0)).contiguous()
        input_probs = beta[
            torch.arange(0, hidden_states, device=device)[None, :, None],
            input_ids_t[:, None, :],
        ].contiguous()
        input_probs *= (input_ids_t != -1)[:, None, :].expand(
            -1, hidden_states, -1
        )

        ys = []
        y = torch.zeros((hidden_states, batch_size), device=device, dtype=dtype)
        for t in range(seq_len - 1, -1, -1):
            if t != seq_len - 1:
                y_max = torch.amax(y, dim=0, keepdim=True)
                y = torch.exp(y - y_max)
                y = _matmul(alpha_exp, y)
                y = torch.log(y) + y_max
            y += input_probs[t, :, :]
            ys.append(y)

        y_max = torch.amax(y, dim=0)
        y = torch.exp(y - y_max.unsqueeze(0))
        y = _matmul(gamma_exp.unsqueeze(0), y).squeeze(0)
        y = torch.log(y) + y_max

        ys.append(y)
        return ys

    def backward(
        self,
        input_ids: torch.Tensor,
        probs,
        alpha_flow: torch.Tensor,
        beta_flow: torch.Tensor,
        gamma_flow: torch.Tensor,
    ) -> None:
        device = self.alpha_exp.device
        alpha_exp = self.alpha_exp
        beta = self.beta
        gamma_exp = torch.softmax(self.gamma, dim=0)
        hidden_states = self.hidden_states
        vocab_size = self.vocab_size
        batch_size, seq_len = input_ids.shape

        input_ids_t = torch.permute(input_ids, (1, 0)).contiguous()
        input_probs = beta[
            torch.arange(0, hidden_states, device=device)[None, :, None],
            input_ids_t[:, None, :],
        ].contiguous()
        input_probs *= (input_ids_t != -1)[:, None, :].expand(
            -1, hidden_states, -1
        )

        flows = []
        pf = gamma_exp.unsqueeze(0) * torch.exp(
            torch.permute(probs[-2], (1, 0)).contiguous() - probs[-1][:, None]
        )
        flows.append(pf)
        gamma_flow.add_(torch.sum(pf, dim=0))

        for t in range(0, seq_len - 1):
            layer_idx = seq_len - t - 1
            pp = probs[layer_idx] - input_probs[t, :, :]
            cp = probs[layer_idx - 1]

            alpha_flow.add_(
                _ib_ib_bj_to_ij(
                    torch.permute(pf, (1, 0)).contiguous(),
                    pp,
                    torch.permute(cp, (1, 0)).contiguous(),
                )
            )

            pp = torch.permute(pp, (1, 0))
            cp = torch.permute(cp, (1, 0))
            pp_max = torch.amax(pp, dim=1, keepdim=True)
            pp_exp = torch.exp(pp - pp_max)

            ratio = pf / pp_exp
            ratio[pp_exp == 0.0] = 0.0
            pf = _matmul(ratio, alpha_exp) * torch.exp(cp - pp_max)

            flows.append(pf)

        flows = torch.stack(flows, dim=0)
        input_ids_t[input_ids_t == -1] = vocab_size
        input_ids_t = input_ids_t[:, :, None].expand(-1, -1, hidden_states)
        input_ids_t = input_ids_t.reshape(seq_len * batch_size, hidden_states)
        beta_flow.scatter_add_(
            0,
            input_ids_t,
            flows.reshape(seq_len * batch_size, hidden_states),
        )

    def loglikelihood(self, input_ids: torch.Tensor, batch_size: int) -> torch.Tensor:
        device = self.alpha_exp.device
        data_size = input_ids.shape[0]

        ll = torch.zeros((), device=device, dtype=self.alpha_exp.dtype)
        for batch_idx in range(0, data_size, batch_size):
            batch_size_ = min(batch_size, data_size - batch_idx)
            input_ids_batch = input_ids[batch_idx : batch_idx + batch_size_].to(device)
            probs = self.forward(input_ids_batch)
            ll += torch.sum(probs[-1])

        return ll


__all__ = ["HMM"]
