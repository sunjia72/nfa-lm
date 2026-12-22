from __future__ import annotations

from dataclasses import dataclass
import math
import os
import time
from typing import Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

from .automata import (
    CONTENT_LABEL,
    NFA,
    Regex,
    STOP_LABEL,
    glushkov_nfa,
    parse_regex,
    require_terminal_stop,
)
from .fpras import (
    ActivePrefixEstimator,
    HMMWeightedNFATensorCounter,
    WeightedCountingContext,
)
from .hmm import HMM


def _model_vocab_size(model: AutoModelForCausalLM) -> int:
    emb = model.get_input_embeddings()
    if emb is None:
        raise ValueError("base model does not expose input embeddings")
    return int(emb.num_embeddings)


def valid_generation_token_mask(
    tokenizer: AutoTokenizer,
    *,
    model_vocab_size: int,
    hmm_vocab_size: int,
    allow_token_ids: Optional[Iterable[int]] = None,
) -> torch.Tensor:
    vocab = min(int(model_vocab_size), int(hmm_vocab_size), int(len(tokenizer)))
    mask = torch.zeros((model_vocab_size,), dtype=torch.bool)
    mask[:vocab] = True
    for token_id in tokenizer.all_special_ids:
        if 0 <= int(token_id) < mask.numel():
            mask[int(token_id)] = False
    if allow_token_ids is not None:
        for token_id in allow_token_ids:
            tid = int(token_id)
            if 0 <= tid < vocab:
                mask[tid] = True
    return mask


def _configured_terminal_token_ids(
    tokenizer: AutoTokenizer,
    base_model: AutoModelForCausalLM,
    *,
    model_vocab_size: int,
) -> Tuple[int, ...]:
    if tokenizer.eos_token_id is None:
        raise ValueError("tokenizer must define eos_token_id")
    candidates: List[int] = [int(tokenizer.eos_token_id)]
    sources = (
        getattr(tokenizer, "eos_token_ids", None),
        getattr(getattr(base_model, "config", None), "eos_token_id", None),
        getattr(
            getattr(base_model, "generation_config", None),
            "eos_token_id",
            None,
        ),
    )
    for source in sources:
        if source is None:
            continue
        values = source if isinstance(source, (list, tuple, set)) else (source,)
        for value in values:
            if isinstance(value, bool):
                raise ValueError("terminal token IDs cannot be booleans")
            token_id = int(value)
            if token_id < 0 or token_id >= int(model_vocab_size):
                raise ValueError(
                    f"configured terminal token_id={token_id} is outside the "
                    "base-model vocabulary"
                )
            candidates.append(token_id)
    return _dedupe_ints(candidates)


def _collapse_terminal_logits(
    logits: torch.Tensor,
    valid_token_mask: torch.Tensor,
    *,
    canonical_eos_token_id: int,
    terminal_token_ids: Sequence[int],
) -> torch.Tensor:
    if logits.ndim != 1 or valid_token_mask.shape != logits.shape:
        raise ValueError("logits and valid token mask must be one-dimensional")
    canonical = int(canonical_eos_token_id)
    aliases = _dedupe_ints(terminal_token_ids)
    if canonical not in aliases:
        raise ValueError("terminal aliases must include canonical EOS")
    if any(token_id < 0 or token_id >= logits.numel() for token_id in aliases):
        raise ValueError("terminal alias is outside the logit vocabulary")
    if not bool(valid_token_mask[canonical].item()):
        raise ValueError("canonical EOS must be a valid generation action")

    scores = logits.to(dtype=torch.float32)
    terminal_index = torch.tensor(aliases, device=logits.device, dtype=torch.long)
    terminal_logit = torch.logsumexp(scores.index_select(0, terminal_index), dim=0)
    scores = scores.masked_fill(
        ~valid_token_mask.to(device=logits.device, dtype=torch.bool),
        float("-inf"),
    )
    scores[canonical] = terminal_logit
    return scores


def _prepare_emissions(
    hmm_model: HMM,
    valid_token_mask: torch.Tensor,
    token_symbol_ids: torch.Tensor,
    *,
    num_symbols: int,
    model_vocab_size: int,
    device: torch.device,
) -> Tuple[torch.Tensor, torch.Tensor]:
    emissions = torch.exp(
        hmm_model.beta.detach().to(dtype=torch.float64, device=device)
    )
    hmm_vocab = int(emissions.shape[1])
    if model_vocab_size < hmm_vocab:
        raise ValueError("valid token mask is shorter than HMM vocab")
    if model_vocab_size > hmm_vocab:
        emissions = torch.nn.functional.pad(
            emissions,
            (0, model_vocab_size - hmm_vocab),
        )
    if valid_token_mask.ndim != 1 or valid_token_mask.numel() != model_vocab_size:
        raise ValueError("valid token mask must have shape [vocab]")
    valid = valid_token_mask.to(device=device, dtype=torch.bool)
    emissions[:, ~valid] = 0.0
    normalizers = emissions.sum(dim=1, keepdim=True)
    if (
        bool((~torch.isfinite(emissions)).any().item())
        or bool((~torch.isfinite(normalizers)).any().item())
        or bool((normalizers <= 0.0).any().item())
    ):
        raise ValueError(
            "each HMM state must assign finite positive mass to valid tokens"
        )
    emissions /= normalizers
    if token_symbol_ids.ndim != 1 or token_symbol_ids.numel() != model_vocab_size:
        raise ValueError("token_symbol_ids must have shape [vocab]")
    token_symbols = token_symbol_ids.to(device=device, dtype=torch.long)
    assigned = token_symbols >= 0
    if bool((assigned & ~valid).any().item()):
        raise ValueError("a token assigned to an NFA symbol is not valid")
    if bool((valid & ~assigned).any().item()):
        raise ValueError("every valid generation token must have an NFA symbol")
    if bool((token_symbols[assigned] >= int(num_symbols)).any().item()):
        raise ValueError("token_symbol_ids contains a symbol outside the alphabet")
    safe_symbols = torch.where(assigned, token_symbols, torch.zeros_like(token_symbols))
    index = safe_symbols.unsqueeze(0).expand(emissions.shape[0], -1)
    symbol_emissions = torch.zeros(
        (emissions.shape[0], int(num_symbols)),
        dtype=emissions.dtype,
        device=device,
    )
    symbol_emissions.scatter_add_(
        1,
        index,
        emissions * assigned.to(dtype=emissions.dtype).unsqueeze(0),
    )
    token_row_sums = emissions.sum(dim=1)
    symbol_row_sums = symbol_emissions.sum(dim=1)
    if not torch.allclose(
        symbol_row_sums,
        token_row_sums,
        rtol=1e-10,
        atol=1e-10,
    ):
        raise RuntimeError(
            "float64 token-to-symbol aggregation did not preserve emission mass"
        )
    if not torch.allclose(
        symbol_row_sums,
        torch.ones_like(symbol_row_sums),
        rtol=1e-10,
        atol=1e-10,
    ):
        raise RuntimeError("float64 symbol-emission rows are not stochastic")
    return emissions, symbol_emissions


def _augment_hmm_with_continuation_start(
    transition: torch.Tensor,
    initial: torch.Tensor,
    token_emissions: torch.Tensor,
    symbol_emissions: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    if transition.ndim != 2 or transition.shape[0] != transition.shape[1]:
        raise ValueError("HMM transition matrix must be square")
    hidden = int(transition.shape[0])
    if initial.ndim != 1 or initial.numel() != hidden:
        raise ValueError("HMM initial distribution has incompatible shape")
    if token_emissions.ndim != 2 or token_emissions.shape[0] != hidden:
        raise ValueError("HMM token emissions have incompatible shape")
    if symbol_emissions.ndim != 2 or symbol_emissions.shape[0] != hidden:
        raise ValueError("HMM symbol emissions have incompatible shape")

    effective_transition = torch.zeros(
        (hidden + 1, hidden + 1),
        dtype=transition.dtype,
        device=transition.device,
    )
    effective_transition[:hidden, :hidden] = transition
    effective_transition[hidden, :hidden] = initial.to(
        device=transition.device,
        dtype=transition.dtype,
    )

    effective_initial = torch.zeros(
        (hidden + 1,),
        dtype=transition.dtype,
        device=transition.device,
    )
    effective_initial[hidden] = 1.0

    effective_token_emissions = torch.nn.functional.pad(
        token_emissions,
        (0, 0, 0, 1),
    )
    effective_symbol_emissions = torch.nn.functional.pad(
        symbol_emissions,
        (0, 0, 0, 1),
    )
    return (
        effective_transition,
        effective_initial,
        effective_token_emissions,
        effective_symbol_emissions,
    )


@dataclass
class ConstrainedGenerationArtifacts:
    base_model: AutoModelForCausalLM
    hmm_model: HMM
    eos_token_id: int
    terminal_token_ids: Tuple[int, ...]
    nfa: NFA
    counter_ctx: WeightedCountingContext
    estimator: ActivePrefixEstimator
    valid_token_mask: torch.Tensor
    token_symbol_ids: torch.Tensor
    stop_symbol_id: int
    effective_hmm_transition: torch.Tensor
    effective_hmm_initial: torch.Tensor
    token_emissions: torch.Tensor
    symbol_emissions: torch.Tensor


@dataclass(frozen=True)
class PreparationConfig:
    n: int
    n_low: Optional[int] = None
    epsilon: float = 0.8
    delta: float = 0.36
    target_parallelism: int = 1
    seed: int = 0
    device: str = "cuda"
    cpu_offload_layers: bool = False


@dataclass(frozen=True)
class _TokenAlphabet:
    class_items: Tuple[Tuple[str, Tuple[int, ...]], ...]
    eos_token_id: int
    terminal_token_ids: Tuple[int, ...]
    valid_mask: torch.Tensor
    token_symbol_ids: torch.Tensor
    other_symbol_id: int
    stop_symbol_id: int

    @property
    def alphabet_size(self) -> int:
        return self.stop_symbol_id + 1

    def regex_labels(
        self,
        label_to_class_names: Mapping[str, Sequence[str]],
    ) -> Dict[str, Tuple[int, ...]]:
        labels: Dict[str, Tuple[int, ...]] = {
            CONTENT_LABEL: tuple(range(self.other_symbol_id + 1)),
            STOP_LABEL: (self.stop_symbol_id,),
        }
        class_symbols = {
            name: symbol
            for symbol, (name, _) in enumerate(self.class_items)
        }
        class_symbols["other"] = self.other_symbol_id
        labels.update(
            (name, (symbol,))
            for name, symbol in class_symbols.items()
            if name != "other"
        )
        for label_name, class_names in label_to_class_names.items():
            name = str(label_name)
            if name in {CONTENT_LABEL, STOP_LABEL}:
                raise ValueError(f"label {name!r} is reserved")
            symbols: List[int] = []
            for class_name in class_names:
                class_key = str(class_name)
                if class_key not in class_symbols:
                    raise ValueError(
                        f"label {name!r} references unknown base class "
                        f"{class_key!r}; valid names are user token classes "
                        "plus 'other'"
                    )
                symbol = int(class_symbols[class_key])
                if symbol not in symbols:
                    symbols.append(symbol)
            labels[name] = tuple(symbols)
        return labels


def _dedupe_ints(values: Sequence[int]) -> Tuple[int, ...]:
    return tuple(dict.fromkeys(int(value) for value in values))


def _normalize_total_token_bounds(
    n: int,
    n_low: Optional[int],
) -> Tuple[int, int]:
    max_total_tokens = int(n)
    min_total_tokens = max_total_tokens if n_low is None else int(n_low)
    if max_total_tokens < 1:
        raise ValueError(
            "n must be positive because it includes the terminal EOS token"
        )
    if min_total_tokens < 1 or min_total_tokens > max_total_tokens:
        raise ValueError(
            "n_low must satisfy 1 <= n_low <= n (including terminal EOS)"
        )
    return min_total_tokens, max_total_tokens


def _normalize_token_classes(
    token_classes: Mapping[str, Sequence[int]],
) -> Tuple[Tuple[str, Tuple[int, ...]], ...]:
    items: List[Tuple[str, Tuple[int, ...]]] = []
    seen_names = set()
    for name, token_ids in token_classes.items():
        class_name = str(name)
        if class_name in {CONTENT_LABEL, STOP_LABEL, "other", "stop"}:
            raise ValueError(
                f"token class name {class_name!r} is reserved by the NFA "
                "alphabet layout"
            )
        if class_name in seen_names:
            raise ValueError(f"duplicate token class name: {class_name!r}")
        ids = _dedupe_ints(token_ids)
        if not ids:
            raise ValueError(
                f"token class {class_name!r} must contain at least one token id"
            )
        items.append((class_name, ids))
        seen_names.add(class_name)
    return tuple(items)


def _build_token_alphabet(
    *,
    tokenizer: AutoTokenizer,
    base_model: AutoModelForCausalLM,
    hmm_model: HMM,
    token_classes: Mapping[str, Sequence[int]],
) -> _TokenAlphabet:
    if tokenizer.eos_token_id is None:
        raise ValueError(
            "tokenizer must define eos_token_id for STOP-aware "
            "variable-length decoding"
        )
    eos_token_id = int(tokenizer.eos_token_id)
    model_vocab = _model_vocab_size(base_model)
    terminal_token_ids = _configured_terminal_token_ids(
        tokenizer,
        base_model,
        model_vocab_size=model_vocab,
    )
    if int(hmm_model.eos_token_id) != eos_token_id:
        raise ValueError(
            "tokenizer and HMM must use the same canonical eos_token_id: "
            f"{eos_token_id} != {int(hmm_model.eos_token_id)}"
        )
    content_mask = valid_generation_token_mask(
        tokenizer,
        model_vocab_size=model_vocab,
        hmm_vocab_size=int(hmm_model.vocab_size),
    )
    valid_mask = valid_generation_token_mask(
        tokenizer,
        model_vocab_size=model_vocab,
        hmm_vocab_size=int(hmm_model.vocab_size),
        allow_token_ids=[eos_token_id],
    )
    if (
        eos_token_id < 0
        or eos_token_id >= valid_mask.numel()
        or not bool(valid_mask[eos_token_id].item())
    ):
        raise ValueError(
            f"eos_token_id={eos_token_id} is not available in the "
            "model/HMM vocabulary"
        )

    class_items = _normalize_token_classes(token_classes)
    owner: Dict[int, str] = {}
    for class_name, token_ids in class_items:
        for token_id in token_ids:
            if token_id == eos_token_id:
                raise ValueError(
                    f"token class {class_name!r} cannot contain eos_token_id"
                )
            if (
                token_id < 0
                or token_id >= content_mask.numel()
                or not bool(content_mask[token_id].item())
            ):
                raise ValueError(
                    f"token_id={token_id} in class {class_name!r} is not a "
                    "valid content generation token"
                )
            if token_id in owner:
                raise ValueError(
                    f"token_id={token_id} appears in both "
                    f"{owner[token_id]!r} and {class_name!r}"
                )
            owner[token_id] = class_name

    other_symbol = len(class_items)
    stop_symbol = other_symbol + 1
    token_symbols = torch.full((model_vocab,), -1, dtype=torch.long)
    token_symbols[content_mask] = other_symbol
    for symbol, (_, token_ids) in enumerate(class_items):
        token_symbols[list(token_ids)] = int(symbol)
    token_symbols[eos_token_id] = stop_symbol
    return _TokenAlphabet(
        class_items=class_items,
        eos_token_id=eos_token_id,
        terminal_token_ids=terminal_token_ids,
        valid_mask=valid_mask,
        token_symbol_ids=token_symbols,
        other_symbol_id=other_symbol,
        stop_symbol_id=stop_symbol,
    )


def _prepare_token_symbol_artifacts(
    *,
    base_model: AutoModelForCausalLM,
    hmm_model: HMM,
    nfa: NFA,
    alphabet: _TokenAlphabet,
    config: PreparationConfig,
) -> ConstrainedGenerationArtifacts:
    min_total_tokens, max_total_tokens = _normalize_total_token_bounds(
        config.n,
        config.n_low,
    )
    dev = torch.device(config.device)
    base_model.eval()
    model_vocab = _model_vocab_size(base_model)
    if dev.type == "cuda":
        base_devices = {parameter.device for parameter in base_model.parameters()}
        base_devices.update(buffer.device for buffer in base_model.buffers())
        if any(base_device.type == "cuda" for base_device in base_devices):
            base_model = base_model.to("cpu").eval()
            torch.cuda.empty_cache()
    hmm_model = hmm_model.to(dev).eval()

    token_symbols = alphabet.token_symbol_ids
    if token_symbols.numel() != model_vocab:
        raise ValueError(
            "token_symbol_ids must have length equal to the model vocabulary size"
        )
    if alphabet.stop_symbol_id > int(nfa.t):
        raise ValueError("stop_symbol_id must be in the NFA alphabet")
    if (
        int(token_symbols[alphabet.eos_token_id].item())
        != alphabet.stop_symbol_id
    ):
        raise ValueError("eos_token_id must be mapped to stop_symbol_id")
    stop_token_ids = torch.nonzero(
        token_symbols == alphabet.stop_symbol_id,
        as_tuple=False,
    ).squeeze(-1)
    if (
        stop_token_ids.numel() != 1
        or int(stop_token_ids[0].item()) != alphabet.eos_token_id
    ):
        raise ValueError("stop_symbol_id must be mapped exclusively to eos_token_id")
    assigned = token_symbols >= 0
    if bool((assigned & ~alphabet.valid_mask).any().item()):
        bad = int(
            torch.nonzero(
                assigned & ~alphabet.valid_mask,
                as_tuple=False,
            )[0].item()
        )
        raise ValueError(
            f"token_id={bad} is assigned to a symbol but is not a valid "
            "generation token"
        )
    if bool((token_symbols > int(nfa.t)).any().item()):
        bad = int(
            torch.nonzero(
                token_symbols > int(nfa.t),
                as_tuple=False,
            )[0].item()
        )
        raise ValueError(
            f"token_id={bad} is assigned to symbol outside the NFA alphabet"
        )

    num_symbols = int(nfa.t) + 1
    token_emissions, symbol_emissions = _prepare_emissions(
        hmm_model,
        alphabet.valid_mask,
        token_symbols,
        num_symbols=num_symbols,
        model_vocab_size=model_vocab,
        device=dev,
    )
    transition = hmm_model.alpha_exp.detach().to(
        device=dev,
        dtype=token_emissions.dtype,
    )
    transition_sums = transition.sum(dim=1, keepdim=True)
    if (
        bool((~torch.isfinite(transition)).any().item())
        or bool((transition < 0.0).any().item())
        or bool((~torch.isfinite(transition_sums)).any().item())
        or bool((transition_sums <= 0.0).any().item())
    ):
        raise ValueError(
            "each HMM state must have a finite non-negative transition row "
            "with positive mass"
        )
    transition = transition / transition_sums
    initial_logits = hmm_model.gamma.detach().to(
        device=dev,
        dtype=token_emissions.dtype,
    )
    if bool((~torch.isfinite(initial_logits)).any().item()):
        raise ValueError("HMM initial logits must be finite")
    (
        effective_hmm_transition,
        effective_hmm_initial,
        token_emissions,
        symbol_emissions,
    ) = _augment_hmm_with_continuation_start(
        transition,
        torch.softmax(initial_logits, dim=0),
        token_emissions,
        symbol_emissions,
    )

    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
    counter_setup_start = time.perf_counter()
    counter = HMMWeightedNFATensorCounter(
        nfa=nfa,
        n=max_total_tokens,
        n_low=min_total_tokens,
        alpha=effective_hmm_transition.detach(),
        symbol_emissions=symbol_emissions.detach(),
        epsilon=float(config.epsilon),
        delta=float(config.delta),
        target_parallelism=int(config.target_parallelism),
        seed=config.seed,
        device=dev,
        cpu_offload_layers=bool(config.cpu_offload_layers),
    )
    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
    setup_runtime = time.perf_counter() - counter_setup_start
    counter_context = counter.run()
    counter_context.setup_runtime_s = setup_runtime
    estimator = ActivePrefixEstimator(counter_context)
    base_model = base_model.to(dev).eval()
    if dev.type == "cuda":
        torch.cuda.synchronize(dev)

    return ConstrainedGenerationArtifacts(
        base_model=base_model,
        hmm_model=hmm_model,
        eos_token_id=alphabet.eos_token_id,
        terminal_token_ids=alphabet.terminal_token_ids,
        nfa=nfa,
        counter_ctx=counter_context,
        estimator=estimator,
        valid_token_mask=alphabet.valid_mask,
        token_symbol_ids=token_symbols,
        stop_symbol_id=alphabet.stop_symbol_id,
        effective_hmm_transition=effective_hmm_transition,
        effective_hmm_initial=effective_hmm_initial,
        token_emissions=token_emissions,
        symbol_emissions=symbol_emissions,
    )


def prepare_nfa_constraint_artifacts(
    *,
    tokenizer: AutoTokenizer,
    base_model: AutoModelForCausalLM,
    hmm_model: HMM,
    nfa: NFA,
    token_classes: Mapping[str, Sequence[int]],
    config: PreparationConfig,
) -> ConstrainedGenerationArtifacts:
    alphabet = _build_token_alphabet(
        tokenizer=tokenizer,
        base_model=base_model,
        hmm_model=hmm_model,
        token_classes=token_classes,
    )
    expected_alphabet = tuple(range(alphabet.alphabet_size))
    actual_alphabet = tuple(nfa.alphabet)
    if (
        int(nfa.t) != alphabet.stop_symbol_id
        or actual_alphabet != expected_alphabet
    ):
        raise ValueError(
            "NFA alphabet must use class symbols 0..C-1 followed by "
            f"other=C and stop=C+1; expected {expected_alphabet}, got "
            f"t={nfa.t} and alphabet={actual_alphabet}"
        )
    return _prepare_token_symbol_artifacts(
        base_model=base_model,
        hmm_model=hmm_model,
        nfa=nfa,
        alphabet=alphabet,
        config=config,
    )


def prepare_regex_constraint_artifacts(
    *,
    tokenizer: AutoTokenizer,
    base_model: AutoModelForCausalLM,
    hmm_model: HMM,
    regex: Regex | str,
    token_classes: Mapping[str, Sequence[int]],
    config: PreparationConfig,
    label_to_class_names: Optional[Mapping[str, Sequence[str]]] = None,
) -> ConstrainedGenerationArtifacts:
    alphabet = _build_token_alphabet(
        tokenizer=tokenizer,
        base_model=base_model,
        hmm_model=hmm_model,
        token_classes=token_classes,
    )
    regex_ast = parse_regex(regex) if isinstance(regex, str) else regex
    require_terminal_stop(regex_ast)
    nfa = glushkov_nfa(
        regex_ast,
        label_to_symbols=alphabet.regex_labels(label_to_class_names or {}),
        alphabet_size=alphabet.alphabet_size,
    )
    return _prepare_token_symbol_artifacts(
        base_model=base_model,
        hmm_model=hmm_model,
        nfa=nfa,
        alphabet=alphabet,
        config=config,
    )


def _median_log_completion_mass(
    log_w_runs: torch.Tensor,
    prior: torch.Tensor,
    emission_cols: torch.Tensor,
) -> torch.Tensor:
    if log_w_runs.ndim != 2 or prior.ndim != 1 or emission_cols.ndim != 2:
        raise ValueError("completion-mass inputs have incompatible ranks")
    if log_w_runs.shape[0] == 0:
        raise ValueError("completion-mass input has no outer repetitions")
    if log_w_runs.shape[1] != prior.numel() or emission_cols.shape[0] != prior.numel():
        raise ValueError("completion-mass hidden-state dimensions do not match")

    device = log_w_runs.device
    log_w_runs = log_w_runs.to(dtype=torch.float64)
    prior = prior.to(device=device, dtype=torch.float64)
    emission_cols = emission_cols.to(device=device)
    neg_inf = torch.tensor(float("-inf"), dtype=torch.float64, device=device)
    log_prior = torch.where(prior > 0.0, torch.log(prior), neg_inf)

    max_cells = max(
        1,
        int(os.environ.get("NFA_FPRAS_LOG_SCORE_MAX_CELLS", "4194304")),
    )
    chunk_size = max(1, max_cells // max(1, int(prior.numel())))
    medians: List[torch.Tensor] = []
    for start in range(0, int(emission_cols.shape[1]), chunk_size):
        stop = min(int(emission_cols.shape[1]), start + chunk_size)
        emissions = emission_cols[:, start:stop].to(dtype=torch.float64)
        log_emissions = torch.where(
            emissions > 0.0,
            torch.log(emissions),
            neg_inf,
        )
        log_joint = log_prior.unsqueeze(1) + log_emissions
        log_denom = torch.logsumexp(log_joint, dim=0)
        run_log_masses = []
        for run_idx in range(int(log_w_runs.shape[0])):
            log_numerator = torch.logsumexp(
                log_joint + log_w_runs[run_idx].unsqueeze(1),
                dim=0,
            )
            run_log_masses.append(
                torch.where(
                    torch.isfinite(log_denom),
                    log_numerator - log_denom,
                    neg_inf,
                )
            )
        medians.append(torch.stack(run_log_masses, dim=0).median(dim=0).values)
    if not medians:
        return torch.empty((0,), dtype=torch.float64, device=device)
    return torch.cat(medians, dim=0)


class ConstrainedGenerator:
    def __init__(
        self,
        artifacts: ConstrainedGenerationArtifacts,
        *,
        device: str = "cuda",
        sampling_temperature: float = 1.0,
        sampling_top_p: float = 1.0,
        sampling_top_k: int = 0,
        constraint_beta: float = 1.0,
    ) -> None:
        self.art = artifacts
        self.device = torch.device(device)
        self.temperature = float(sampling_temperature)
        self.top_p = float(sampling_top_p)
        self.top_k = int(sampling_top_k)
        self.constraint_beta = float(constraint_beta)
        if not math.isfinite(self.temperature) or self.temperature <= 0.0:
            raise ValueError("sampling_temperature must be positive")
        if not math.isfinite(self.top_p) or not (0.0 < self.top_p <= 1.0):
            raise ValueError("sampling_top_p must be in (0, 1]")
        if self.top_k < 0:
            raise ValueError("sampling_top_k must be non-negative")
        if not math.isfinite(self.constraint_beta) or self.constraint_beta < 0.0:
            raise ValueError("constraint_beta must be finite and non-negative")
        self.alpha = artifacts.effective_hmm_transition.detach().to(self.device)
        self.initial_eta = artifacts.effective_hmm_initial.detach().to(self.device)
        self.valid_mask = artifacts.valid_token_mask.to(self.device)
        self.token_symbol_ids = artifacts.token_symbol_ids.to(self.device)
        self.token_ids_by_symbol: Dict[int, torch.Tensor] = {}
        for sym in range(int(artifacts.symbol_emissions.shape[1])):
            token_ids = torch.nonzero(self.token_symbol_ids == int(sym), as_tuple=False).squeeze(-1)
            if token_ids.numel() > 0:
                self.token_ids_by_symbol[int(sym)] = token_ids
        self.token_emissions = artifacts.token_emissions.to(self.device)
        self.eos_token_id = int(artifacts.eos_token_id)
        self.terminal_token_ids = tuple(
            int(token_id) for token_id in artifacts.terminal_token_ids
        )
        self.stop_symbol_id = int(artifacts.stop_symbol_id)
        self.num_symbols = int(artifacts.symbol_emissions.shape[1])
        self.last_runtime_s: Optional[float] = None
        self.last_perf: Dict[str, float] = {}

    def _mask_logits(self, logits: torch.Tensor) -> torch.Tensor:
        if logits.numel() != self.valid_mask.numel():
            raise ValueError("logit vocabulary does not match valid token mask")
        return _collapse_terminal_logits(
            logits,
            self.valid_mask,
            canonical_eos_token_id=self.eos_token_id,
            terminal_token_ids=self.terminal_token_ids,
        )

    def _posterior_after_token(
        self,
        eta: torch.Tensor,
        token_id: int,
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        prior = torch.matmul(eta, self.alpha)
        obs = prior * self.token_emissions[:, int(token_id)]
        z = obs.sum()
        if bool((z > 0.0).item()):
            return obs / z, z
        return eta, z

    def _initial_hmm_state(self) -> torch.Tensor:
        return self.initial_eta.clone()

    def _sample_from_scores(self, scores: torch.Tensor) -> int:
        valid = torch.isfinite(scores)
        if not bool(valid.any().item()):
            raise RuntimeError("constrained decoder found no token with positive weighted mass")
        idx = torch.nonzero(valid, as_tuple=False).squeeze(-1)
        vals = scores.index_select(0, idx) / self.temperature
        if self.top_k > 0 and vals.numel() > self.top_k:
            vals, pos = torch.topk(vals, k=self.top_k)
            idx = idx.index_select(0, pos)
        probs = torch.softmax(vals, dim=0)
        if self.top_p < 1.0 and probs.numel() > 1:
            sorted_probs, order = torch.sort(probs, descending=True)
            cumulative = torch.cumsum(sorted_probs, dim=0)
            keep = cumulative <= self.top_p
            keep[0] = True
            first_above = torch.nonzero(cumulative > self.top_p, as_tuple=False)
            if first_above.numel() > 0:
                keep[int(first_above[0].item())] = True
            idx = idx.index_select(0, order[keep])
            probs = sorted_probs[keep]
            probs = probs / probs.sum()
        pos = torch.multinomial(probs, num_samples=1).item()
        return int(idx[int(pos)].item())

    def _guided_scores(
        self,
        *,
        logits: torch.Tensor,
        eta: torch.Tensor,
        active_mask: int,
        remaining_after_next: int,
        perf: Dict[str, float],
    ) -> torch.Tensor:
        t0 = time.perf_counter()
        active_by_symbol: Dict[int, int] = {}
        for sym in range(self.num_symbols):
            next_active = self.art.estimator.advance_active_mask(active_mask, sym)
            if next_active:
                active_by_symbol[int(sym)] = next_active
        if not active_by_symbol:
            raise RuntimeError("NFA has no continuation before constrained scoring")

        log_w_run_vectors = self.art.estimator.estimate_log_w_run_vectors_from_masks(
            active_mask_by_key=active_by_symbol,
            remaining=remaining_after_next,
        )
        perf["weighted_estimate_s"] += time.perf_counter() - t0

        t_score = time.perf_counter()
        log_probs = torch.log_softmax(logits.to(dtype=torch.float32), dim=-1)
        scores = torch.full_like(log_probs, float("-inf"))
        prior = torch.matmul(eta, self.alpha)

        for sym, log_w_runs in log_w_run_vectors.items():
            token_idx = self.token_ids_by_symbol.get(int(sym))
            if token_idx is None:
                continue
            log_w_runs = log_w_runs.to(device=self.device, dtype=torch.float64)
            if not bool(torch.isfinite(log_w_runs).any().item()):
                continue
            emission_cols = self.token_emissions.index_select(1, token_idx)
            log_p_alpha = _median_log_completion_mass(
                log_w_runs,
                prior,
                emission_cols,
            ).to(dtype=log_probs.dtype)
            finite = torch.isfinite(log_p_alpha)
            finite_scores = log_probs.index_select(0, token_idx) + self.constraint_beta * log_p_alpha
            finite_scores = torch.where(
                finite,
                finite_scores,
                torch.full_like(finite_scores, float("-inf")),
            )
            scores[token_idx] = finite_scores
        perf["score_build_s"] += time.perf_counter() - t_score

        return scores

    @torch.inference_mode()
    def generate(self, prompt_ids: Sequence[int], *, max_new_tokens: int) -> List[int]:
        model = self.art.base_model
        max_total = int(self.art.counter_ctx.n)
        min_total = int(self.art.counter_ctx.n_low)
        if int(max_new_tokens) != max_total:
            raise ValueError(
                "this constrained generator expects max_new_tokens == "
                "prepared max_total_tokens (including terminal EOS)"
            )

        input_ids = torch.tensor([list(prompt_ids)], dtype=torch.long, device=self.device)
        attention_mask = torch.ones_like(input_ids)
        eta = self._initial_hmm_state()
        active_mask = self.art.estimator.initial_active_mask()
        generated: List[int] = []
        stopped = False
        perf = {
            "lm_prefill_s": 0.0,
            "lm_decode_s": 0.0,
            "weighted_estimate_s": 0.0,
            "score_build_s": 0.0,
            "sampling_s": 0.0,
        }

        if self.device.type == "cuda":
            torch.cuda.synchronize(self.device)
        start = time.perf_counter()

        t_lm = time.perf_counter()
        out = model(input_ids=input_ids, attention_mask=attention_mask, use_cache=True)
        perf["lm_prefill_s"] += time.perf_counter() - t_lm
        next_logits = self._mask_logits(out.logits[0, -1, :])
        past_key_values = out.past_key_values

        for step in range(max_total):
            remaining_after_next = max_total - step - 1
            scores = self._guided_scores(
                logits=next_logits,
                eta=eta,
                active_mask=active_mask,
                remaining_after_next=remaining_after_next,
                perf=perf,
            )
            t_sample = time.perf_counter()
            token_id = self._sample_from_scores(scores)
            perf["sampling_s"] += time.perf_counter() - t_sample

            generated.append(token_id)
            token_symbol = int(self.token_symbol_ids[token_id].item())
            if token_symbol < 0:
                raise RuntimeError(f"sampled token_id={token_id} is not mapped to any NFA symbol")
            active_mask = self.art.estimator.advance_active_mask(active_mask, token_symbol)
            eta, _ = self._posterior_after_token(eta, token_id)

            if token_id == self.eos_token_id:
                if token_symbol != self.stop_symbol_id:
                    raise RuntimeError("EOS token is not mapped to the STOP symbol")
                stopped = True
                break
            if token_symbol == self.stop_symbol_id:
                raise RuntimeError("a non-EOS token is mapped to the STOP symbol")
            if len(generated) >= max_total:
                break
            t_lm = time.perf_counter()
            next_input = torch.tensor([[token_id]], dtype=torch.long, device=self.device)
            attention_mask = torch.cat(
                (attention_mask, torch.ones((1, 1), dtype=attention_mask.dtype, device=self.device)),
                dim=1,
            )
            out = model(
                input_ids=next_input,
                attention_mask=attention_mask,
                past_key_values=past_key_values,
                use_cache=True,
            )
            perf["lm_decode_s"] += time.perf_counter() - t_lm
            next_logits = self._mask_logits(out.logits[0, -1, :])
            past_key_values = out.past_key_values

        if not stopped:
            raise RuntimeError("constrained generation reached the length cap without sampling EOS/STOP")
        if not generated or generated[-1] != self.eos_token_id:
            raise RuntimeError("constrained generation did not return a terminal EOS token")
        if any(token_id == self.eos_token_id for token_id in generated[:-1]):
            raise RuntimeError("constrained generation returned a nonterminal EOS token")
        if not (min_total <= len(generated) <= max_total):
            raise RuntimeError(
                "constrained generation sampled EOS outside the min/max total-token bounds"
            )
        if not self.art.estimator.mask_is_accepting(active_mask):
            raise RuntimeError("constrained generation ended in a non-accepting NFA state")

        if self.device.type == "cuda":
            torch.cuda.synchronize(self.device)
        self.last_runtime_s = time.perf_counter() - start
        self.last_perf = perf
        return generated


__all__ = [
    "ConstrainedGenerationArtifacts", "ConstrainedGenerator",
    "PreparationConfig", "prepare_nfa_constraint_artifacts",
    "prepare_regex_constraint_artifacts", "valid_generation_token_mask",
]
