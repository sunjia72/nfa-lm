from __future__ import annotations

from collections import defaultdict
import math
import os
import time
from dataclasses import dataclass
from functools import lru_cache
from typing import Dict, Iterable, Iterator, List, Optional, Sequence, Set, Tuple

import torch

from ._mask_storage import (
    MASK_WORD_BITS,
    MASK_WORD_MAX,
    LayerMaskLayout,
    TensorWeightedLayerData,
    _as_mask_words,
    _coalesce_bucket_mask_ids,
    _coalesce_buckets,
    _compact_mask_ids,
    _empty_mask_words,
    _mask_words_from_indices,
)
from .automata import NFA, PADDING, State, UnrolledNFA, unroll_nfa


@dataclass
class HyperParams:
    ns: int
    nt: int
    nu: int
    theta: int
    strategy: str
    x: Optional[float] = None
    y: Optional[float] = None
    z: Optional[float] = None


@lru_cache(maxsize=4096)
def _majority_tail_cached(n: int, p_round: float) -> float:
    p = p_round
    if p <= 0.0:
        return 0.0
    if p >= 1.0:
        return 1.0
    k0 = n // 2 + 1
    log_pmf = (
        math.lgamma(n + 1)
        - math.lgamma(k0 + 1)
        - math.lgamma(n - k0 + 1)
        + k0 * math.log(p)
        + (n - k0) * math.log(1.0 - p)
    )
    pmf = math.exp(log_pmf)
    tail = pmf
    for k in range(k0 + 1, n + 1):
        pmf *= ((n - k + 1) / k) * (p / (1.0 - p))
        tail += pmf
    return min(1.0, max(0.0, tail))


@lru_cache(maxsize=4096)
def chase(p: float, alpha: float, max_n: int = 4096) -> int:
    if not (0.0 <= p <= 1.0 and 0.0 <= alpha <= 1.0):
        return math.inf
    if max_n < 1:
        return math.inf
    if alpha >= 1.0:
        return 1
    if alpha == 0.0 and p > 0.0:
        return math.inf
    if p >= 0.5:
        return 1 if p <= alpha else math.inf
    for n in range(1, max_n + 1, 2):
        if _majority_tail_cached(n, p) <= alpha:
            return n
    return math.inf


def _next_odd(n: int) -> int:
    n = max(1, int(n))
    return n if n % 2 == 1 else n + 1


@lru_cache(maxsize=256)
def _compute_fastnfa_params(
    n: int,
    q_u_size: int,
    epsilon: float,
    delta: float,
    strategy: str,
    target_parallelism: int,
) -> HyperParams:
    kappa = epsilon / (1.0 + epsilon)
    denom = max(kappa * kappa * (1.0 - kappa), 1e-15)

    def make_params(
        x: float, y: float, z: float, label: str
    ) -> Optional[HyperParams]:
        nt = chase(1.0 / x, 1.0 / max(z * max(q_u_size, 1), 1.0))
        nu = chase((1.0 / y) + (2.0 / z), delta)
        if nt == math.inf or nu == math.inf:
            return None
        ns = int(math.ceil(x * (n + 1) * ((1.0 + kappa) ** 2) / denom))
        theta = int(math.ceil(y * (1.0 + kappa) * ns * nt * max(q_u_size, 1)))
        return HyperParams(
            ns=ns,
            nt=int(nt),
            nu=int(nu),
            theta=theta,
            strategy=label,
            x=x,
            y=y,
            z=z,
        )

    if strategy == "fastnfa_orig":
        p = make_params(4.0, 16.0, 16.0, "fastnfa_orig")
        if p is not None:
            return p

    if strategy == "fastnfa_opt":
        c = max(1, target_parallelism)
        lo, hi = 1e-6, 0.499999
        best = lo
        for _ in range(25):
            mid = 0.5 * (lo + hi)
            nu_mid = chase(mid, delta)
            if nu_mid != math.inf and nu_mid <= c:
                best = mid
                lo = mid
            else:
                hi = mid

        y = 1_000_000.0
        denom_z = max(best - (1.0 / y), 1e-6)
        z = max(4.01, 2.0 / denom_z)

        best_cfg = None
        best_obj = math.inf
        x = 2.01
        while x <= 40.0:
            candidate = make_params(x, y, z, "fastnfa_opt")
            if candidate is not None:
                obj = candidate.ns * candidate.nt
                if obj < best_obj:
                    best_obj = obj
                    best_cfg = candidate
            x += 0.5

        if best_cfg is not None:
            x = max(2.01, best_cfg.x - 1.0)
            x_hi = best_cfg.x + 1.0
            while x <= x_hi:
                candidate = make_params(x, y, z, "fastnfa_opt")
                if candidate is not None:
                    obj = candidate.ns * candidate.nt
                    if obj < best_obj:
                        best_obj = obj
                        best_cfg = candidate
                x += 0.05

        if best_cfg is not None:
            return best_cfg

    ns = int(math.ceil(4.0 * (n + 1) * ((1.0 + kappa) ** 2) / denom))
    nt = _next_odd(math.ceil(8.0 * math.log(max(16.0 * max(q_u_size, 1), 2.0))))
    nu = _next_odd(math.ceil(8.0 * math.log(1.0 / max(delta, 1e-300))))
    theta = int(math.ceil(16.0 * (1.0 + kappa) * ns * nt * max(q_u_size, 1)))
    return HyperParams(ns=ns, nt=nt, nu=nu, theta=theta, strategy="paper")
@dataclass
class TensorWeightedRunData:
    layers: List[TensorWeightedLayerData]
    failed: bool = False


@dataclass
class CounterWorkloadStats:
    compact_nfa_states: int = 0
    unrolled_states: int = 0
    max_unrolled_layer_width: int = 0
    reachable_unrolled_labeled_edges: int = 0
    hmm_product_transition_rows: int = 0
    q_u_size: int = 0
    ns: int = 0
    nt: int = 0
    nu: int = 0
    gamma: int = 0
    theta: Optional[int] = None
    projection_table_layers: int = 0
    projection_fallback_layers: int = 0
    projection_adaptive_intern_layers: int = 0
    projection_preintern_fallback_layers: int = 0
    projection_postintern_fallback_layers: int = 0
    projection_input_masks: int = 0
    projection_unique_masks: int = 0
    projection_table_cells: int = 0
    mask_id_layers: int = 0
    mask_dictionary_entries: int = 0
    mask_dictionary_cells: int = 0
    mask_id_rows: int = 0
    scalar_id_coalesce_calls: int = 0
    scalar_id_coalesce_input_rows: int = 0
    expanded_candidate_rows: int = 0
    post_first_thinning_rows: int = 0
    coalesced_rows: int = 0
    post_second_thinning_rows: int = 0
    stored_occupied_bucket_rows: int = 0
    peak_gpu_allocated_bytes: int = 0
    peak_gpu_reserved_bytes: int = 0


@dataclass
class WeightedCountingContext:
    nfa: NFA
    unfa: UnrolledNFA
    runs: List[TensorWeightedRunData]
    ns: int
    nt: int
    nu: int
    n: int
    n_low: int
    hidden_states: int
    num_symbols: int
    runtime_s: float
    hyperparams: Optional[HyperParams] = None
    compute_device: Optional[str] = None
    layers_stored_on_cpu: bool = False
    workload_stats: Optional[CounterWorkloadStats] = None
    setup_runtime_s: Optional[float] = None


@dataclass
class TensorLayerQTransitions:
    z: torch.Tensor
    sym_code: torch.Tensor
    child: torch.Tensor
    zp: torch.Tensor
    log_psi: torch.Tensor
    owner_group: torch.Tensor
    edge_owner_group: torch.Tensor
    edge_child: torch.Tensor
    num_owner_groups: int
    has_owner_prefix: bool


@dataclass
class TensorProjectionTable:
    bucket_mask_ids: torch.Tensor
    values: Optional[torch.Tensor]
    projected_mask_ids: Optional[torch.Tensor] = None
    current_mask_values: Optional[torch.Tensor] = None

    @property
    def uses_mask_ids(self) -> bool:
        return self.projected_mask_ids is not None


class _SampleBudgetExceeded(RuntimeError):
    pass


def _empty_long(device: torch.device) -> torch.Tensor:
    return torch.empty((0,), dtype=torch.long, device=device)


def _median_raw_by_segment(
    batch_ids: torch.Tensor,
    segment_ids: torch.Tensor,
    multiplicities: torch.Tensor,
    *,
    num_segments: int,
    ns: int,
    nt: int,
) -> torch.Tensor:
    if batch_ids.numel() == 0:
        return torch.zeros((num_segments,), dtype=torch.float32, device=batch_ids.device)
    linear = segment_ids.to(dtype=torch.long) * int(nt) + batch_ids
    counts = torch.zeros(
        (int(num_segments) * int(nt),),
        dtype=torch.long,
        device=batch_ids.device,
    )
    counts.scatter_add_(0, linear, multiplicities.to(dtype=torch.long))
    counts = counts.reshape(int(num_segments), int(nt)).to(dtype=torch.float64)
    return (counts / float(ns)).median(dim=1).values


def _expand_ranges_with_owners(
    starts: torch.Tensor,
    lengths: torch.Tensor,
    *,
    total: Optional[int] = None,
) -> Tuple[torch.Tensor, torch.Tensor]:
    if starts.numel() == 0:
        empty = _empty_long(starts.device)
        return empty, empty
    total = int(lengths.sum().item()) if total is None else int(total)
    if total <= 0:
        empty = _empty_long(starts.device)
        return empty, empty
    lengths = lengths.to(dtype=torch.long)
    owners = torch.repeat_interleave(
        torch.arange(starts.numel(), dtype=torch.long, device=starts.device),
        lengths.to(dtype=torch.long),
        output_size=total,
    )
    owner_offsets = torch.cumsum(lengths, dim=0) - lengths
    expanded = starts.to(dtype=torch.long).index_select(0, owners)
    expanded += torch.arange(total, dtype=torch.long, device=starts.device)
    expanded -= owner_offsets.index_select(0, owners)
    return expanded, owners


_MAX_EXACT_FLOAT32_BINOMIAL_TRIALS = 1 << 24
_MAX_EXACT_BINOMIAL_TRIALS = (1 << 53) - 1


def _thin_multiplicities(
    multiplicities: torch.Tensor,
    probabilities: torch.Tensor,
    *,
    gen: Optional[torch.Generator] = None,
    max_count_bound: Optional[int] = None,
) -> torch.Tensor:
    if multiplicities.numel() == 0:
        return torch.empty_like(multiplicities, dtype=torch.long)
    counts = multiplicities.to(dtype=torch.long)
    max_count = (
        int(counts.max().item())
        if max_count_bound is None
        else int(max_count_bound)
    )
    if max_count < 0:
        raise ValueError("max_count_bound must be non-negative")

    probability_dtype = probabilities.dtype
    use_float32 = (
        max_count <= _MAX_EXACT_FLOAT32_BINOMIAL_TRIALS
        and probability_dtype
        in {torch.float16, torch.bfloat16, torch.float32}
    )
    binomial_dtype = torch.float32 if use_float32 else torch.float64
    probabilities = probabilities.to(
        device=counts.device,
        dtype=binomial_dtype,
    ).clamp(0.0, 1.0)
    chunk_limit = (
        _MAX_EXACT_FLOAT32_BINOMIAL_TRIALS
        if use_float32
        else _MAX_EXACT_BINOMIAL_TRIALS
    )
    if max_count <= chunk_limit:
        return torch.binomial(
            counts.to(dtype=binomial_dtype),
            probabilities,
            generator=gen,
        ).to(dtype=torch.long)

    remaining = counts.clone()
    out = torch.zeros_like(remaining)
    num_chunks = max(
        1,
        (max_count + chunk_limit - 1) // chunk_limit,
    )
    for _ in range(num_chunks):
        trials = torch.clamp(remaining, max=chunk_limit)
        draws = torch.binomial(
            trials.to(dtype=binomial_dtype),
            probabilities,
            generator=gen,
        ).to(dtype=torch.long)
        out += draws
        remaining -= trials
    return out


class HMMWeightedNFATensorCounter:
    def __init__(
        self,
        *,
        nfa: NFA,
        n: int,
        n_low: Optional[int],
        alpha: torch.Tensor,
        symbol_emissions: torch.Tensor,
        epsilon: float = 0.8,
        delta: float = 0.36,
        target_parallelism: int = 1,
        seed: int = 0,
        device: str | torch.device = "cuda",
        cpu_offload_layers: bool = False,
    ) -> None:
        if epsilon <= 0.0:
            raise ValueError("epsilon must be positive")
        if not (0.0 < delta < 1.0):
            raise ValueError("delta must satisfy 0 < delta < 1")
        if target_parallelism <= 0:
            raise ValueError("target_parallelism must be positive")
        if symbol_emissions.ndim != 2:
            raise ValueError("symbol_emissions must have shape [hidden, symbols]")
        if alpha.ndim != 2 or alpha.shape[0] != alpha.shape[1]:
            raise ValueError("alpha must be a square transition matrix")
        if alpha.shape[0] != symbol_emissions.shape[0]:
            raise ValueError("HMM transition and emission hidden dimensions do not match")

        self.nfa = nfa
        self.n = int(n)
        self.n_low = int(n if n_low is None else n_low)
        self.unfa = unroll_nfa(nfa, self.n, self.n_low)
        self.seed = int(seed)
        self.device = torch.device(device)
        env_cpu_offload = os.environ.get("NFA_FPRAS_CPU_OFFLOAD", "").strip().lower()
        self.cpu_offload_layers = (
            self.device.type == "cuda"
            and (
                bool(cpu_offload_layers)
                or env_cpu_offload in {"1", "true", "yes", "on"}
            )
        )
        if self.device.type == "cuda":
            device_index = self.device.index
            if device_index is None:
                device_index = torch.cuda.current_device()
            total_mem = torch.cuda.get_device_properties(device_index).total_memory
            high_mem_gpu = total_mem >= 40 * 1024**3
            storage_fraction = float(
                os.environ.get("NFA_FPRAS_GPU_LAYER_STORAGE_FRACTION", "0.60")
            )
            if not (0.0 <= storage_fraction <= 1.0):
                raise ValueError("NFA_FPRAS_GPU_LAYER_STORAGE_FRACTION must be in [0, 1]")
            self.gpu_layer_storage_limit = (
                int(total_mem * storage_fraction)
                if storage_fraction > 0.0
                else None
            )
        else:
            high_mem_gpu = False
            self.gpu_layer_storage_limit = None
        default_expand_rows = 128_000_000 if high_mem_gpu else 64_000_000
        self.max_expand_rows = int(os.environ.get("NFA_FPRAS_MAX_EXPAND_ROWS", str(default_expand_rows)))
        default_projection_cells = 64_000_000 if high_mem_gpu else 16_000_000
        self.sparse_projection_max_cells = int(
            os.environ.get(
                "NFA_FPRAS_SPARSE_PROJECTION_MAX_CELLS",
                str(default_projection_cells),
            )
        )
        default_intern_cells = 256_000_000 if high_mem_gpu else 64_000_000
        self.sparse_projection_intern_max_cells = int(
            os.environ.get(
                "NFA_FPRAS_SPARSE_PROJECTION_INTERN_MAX_CELLS",
                str(default_intern_cells),
            )
        )
        mask_ids_setting = os.environ.get("NFA_FPRAS_PERSISTENT_MASK_IDS", "1")
        if mask_ids_setting.strip().lower() not in {"0", "1", "false", "true", "no", "yes"}:
            raise ValueError("NFA_FPRAS_PERSISTENT_MASK_IDS must be a boolean value")
        self.persistent_mask_ids = mask_ids_setting.strip().lower() in {"1", "true", "yes"}
        if self.sparse_projection_max_cells < 0:
            raise ValueError("NFA_FPRAS_SPARSE_PROJECTION_MAX_CELLS must be non-negative")
        if self.sparse_projection_intern_max_cells < 0:
            raise ValueError(
                "NFA_FPRAS_SPARSE_PROJECTION_INTERN_MAX_CELLS must be non-negative"
            )
        self.hidden = int(alpha.shape[0])
        self.num_symbols = int(symbol_emissions.shape[1])
        q_u_size = self.hidden * sum(len(layer) for layer in self.unfa.layers)
        self.q_u_size = int(q_u_size)
        self.hyperparams = _compute_fastnfa_params(
            n=len(self.unfa.layers) - 1,
            q_u_size=int(q_u_size),
            epsilon=float(epsilon),
            delta=float(delta),
            strategy="fastnfa_opt",
            target_parallelism=int(target_parallelism),
        )
        self.ns = int(self.hyperparams.ns)
        self.nt = int(self.hyperparams.nt)
        self.nu = int(self.hyperparams.nu)
        self.gamma = self.ns * self.nt
        self.theta = int(self.hyperparams.theta)
        self.alphabet = list(self.unfa.alphabet)
        self.sym_to_code = {int(sym): idx for idx, sym in enumerate(self.alphabet)}
        self.mask_layouts = [
            LayerMaskLayout(len(layer))
            for layer in self.unfa.layers
        ]
        self._mask_bit_weights = torch.bitwise_left_shift(
            torch.ones((MASK_WORD_BITS,), dtype=torch.long, device=self.device),
            torch.arange(MASK_WORD_BITS, dtype=torch.long, device=self.device),
        )
        alpha_dev = alpha.detach().to(device=self.device, dtype=torch.float64)
        emit_dev = symbol_emissions.detach().to(device=self.device, dtype=torch.float64)
        if (
            bool((~torch.isfinite(alpha_dev)).any().item())
            or bool((~torch.isfinite(emit_dev)).any().item())
            or bool((alpha_dev < 0).any().item())
            or bool((emit_dev < 0).any().item())
        ):
            raise ValueError("HMM probabilities must be finite and non-negative")
        self._hmm_channel_tensors: Dict[
            int,
            Tuple[torch.Tensor, torch.Tensor, torch.Tensor],
        ] = {}
        for sym in self.alphabet:
            if sym == PADDING:
                z = torch.arange(self.hidden, dtype=torch.long, device=self.device)
                self._hmm_channel_tensors[int(sym)] = (
                    z,
                    z,
                    torch.zeros((self.hidden,), dtype=torch.float32, device=self.device),
                )
                continue
            if not 0 <= sym < self.num_symbols:
                empty = _empty_long(self.device)
                self._hmm_channel_tensors[int(sym)] = (
                    empty,
                    empty,
                    torch.empty((0,), dtype=torch.float32, device=self.device),
                )
                continue
            positive = (alpha_dev > 0.0) & (emit_dev[:, int(sym)] > 0.0).unsqueeze(0)
            channels = torch.nonzero(positive, as_tuple=False)
            z, zp = channels[:, 0], channels[:, 1]
            log_psi = (
                torch.log(alpha_dev[z, zp])
                + torch.log(emit_dev[zp, int(sym)])
            ).to(dtype=torch.float32)
            self._hmm_channel_tensors[int(sym)] = (
                z,
                zp,
                log_psi,
            )

        self._projection_masks: List[Dict[int, torch.Tensor]] = []
        self._projection_word_groups: List[
            Dict[int, Tuple[Tuple[Tuple[int, int], ...], ...]]
        ] = []
        self._q_transitions_by_layer: List[List[TensorLayerQTransitions]] = []
        q_transition_cache: Dict[Tuple[Tuple[int, int], ...], TensorLayerQTransitions] = {}
        depth = len(self.unfa.layers) - 1
        for layer_idx in range(depth):
            curr_nodes = self.unfa.layers[layer_idx]
            next_index = self.unfa.col_index[layer_idx + 1]
            layer_succ: List[List[Tuple[int, int]]] = []
            current_layout = self.mask_layouts[layer_idx]
            next_layout = self.mask_layouts[layer_idx + 1]
            scalar_projection = (
                current_layout.num_words == 1
                and next_layout.num_words == 1
            )
            proj_masks: Dict[int, torch.Tensor] = {}
            projection_word_groups: Dict[
                int,
                List[Tuple[Tuple[int, int], ...]],
            ] = {}
            for sym in self.alphabet:
                proj_masks[int(sym)] = (
                    torch.zeros(
                        (len(self.unfa.layers[layer_idx + 1]),),
                        dtype=torch.long,
                        device=self.device,
                    )
                    if scalar_projection
                    else _empty_long(self.device)
                )
                projection_word_groups[int(sym)] = (
                    []
                    if scalar_projection
                    else [tuple() for _ in curr_nodes]
                )
            for curr_idx, node in enumerate(curr_nodes):
                entries: List[Tuple[int, int]] = []
                _, curr_bit_idx = current_layout.bit_location(curr_idx)
                curr_bit = 1 << curr_bit_idx
                for sym in self.alphabet:
                    word_masks: Dict[int, int] = {}
                    children = sorted(
                        set(self.unfa.succ.get(node, {}).get(sym, ())),
                        key=next_index.__getitem__,
                    )
                    for child in children:
                        child_idx = next_index[child]
                        entries.append((int(sym), int(child_idx)))
                        if scalar_projection:
                            proj_masks[int(sym)][child_idx] = (
                                proj_masks[int(sym)][child_idx] | curr_bit
                            )
                        else:
                            child_word, child_bit = next_layout.bit_location(child_idx)
                            word_masks[child_word] = (
                                word_masks.get(child_word, 0) | (1 << child_bit)
                            )
                    if not scalar_projection:
                        projection_word_groups[int(sym)][curr_idx] = tuple(
                            sorted(word_masks.items())
                        )
                layer_succ.append(entries)
            self._projection_masks.append(proj_masks)
            self._projection_word_groups.append({
                sym: tuple(groups)
                for sym, groups in projection_word_groups.items()
            })
            layer_transitions: List[TensorLayerQTransitions] = []
            for entries in layer_succ:
                cache_key = tuple(entries)
                trans = q_transition_cache.get(cache_key)
                if trans is None:
                    trans = self._build_q_transition_data(entries)
                    q_transition_cache[cache_key] = trans
                layer_transitions.append(trans)
            self._q_transitions_by_layer.append(layer_transitions)

        self._successor_mask_words_by_layer: List[List[torch.Tensor]] = []
        successor_mask_cache: Dict[Tuple[int, int], torch.Tensor] = {}
        for layer_idx, layer_transitions in enumerate(self._q_transitions_by_layer):
            next_layout = self.mask_layouts[layer_idx + 1]
            layer_successors: List[torch.Tensor] = []
            for trans in layer_transitions:
                cache_key = (id(trans), int(next_layout.num_words))
                packed = successor_mask_cache.get(cache_key)
                if packed is None:
                    packed = (
                        self._pack_successor_mask_words(
                            trans=trans,
                            layout=next_layout,
                        )
                        if trans.has_owner_prefix
                        else _empty_mask_words(self.device, next_layout.num_words)
                    )
                    successor_mask_cache[cache_key] = packed
                layer_successors.append(packed)
            self._successor_mask_words_by_layer.append(layer_successors)

        self._unrolled_states = sum(len(layer) for layer in self.unfa.layers)
        self._max_unrolled_layer_width = max(
            (len(layer) for layer in self.unfa.layers),
            default=0,
        )
        self._reachable_unrolled_labeled_edges = sum(
            len(children)
            for layer in self.unfa.layers[:-1]
            for node in layer
            for children in self.unfa.succ.get(node, {}).values()
        )
        self._hmm_product_transition_rows = sum(
            int(trans.z.numel())
            for layer_transitions in self._q_transitions_by_layer
            for trans in layer_transitions
        )
        self.workload_stats = self._new_workload_stats()

    def _new_workload_stats(self) -> CounterWorkloadStats:
        return CounterWorkloadStats(
            compact_nfa_states=len(self.nfa.states),
            unrolled_states=int(self._unrolled_states),
            max_unrolled_layer_width=int(self._max_unrolled_layer_width),
            reachable_unrolled_labeled_edges=int(
                self._reachable_unrolled_labeled_edges
            ),
            hmm_product_transition_rows=int(self._hmm_product_transition_rows),
            q_u_size=int(self.q_u_size),
            ns=int(self.ns),
            nt=int(self.nt),
            nu=int(self.nu),
            gamma=int(self.ns) * int(self.nt),
            theta=None if self.theta is None else int(self.theta),
        )

    def _empty_q_transition_data(self) -> TensorLayerQTransitions:
        return TensorLayerQTransitions(
            z=_empty_long(self.device),
            sym_code=_empty_long(self.device),
            child=_empty_long(self.device),
            zp=_empty_long(self.device),
            log_psi=torch.empty((0,), dtype=torch.float32, device=self.device),
            owner_group=_empty_long(self.device),
            edge_owner_group=_empty_long(self.device),
            edge_child=_empty_long(self.device),
            num_owner_groups=0,
            has_owner_prefix=False,
        )

    def _build_q_transition_data(
        self,
        succ_entries: Sequence[Tuple[int, int]],
    ) -> TensorLayerQTransitions:
        if not succ_entries:
            return self._empty_q_transition_data()

        children_by_sym: Dict[int, List[int]] = defaultdict(list)
        for sym, child_idx in succ_entries:
            children_by_sym[int(sym)].append(int(child_idx))
        children_by_sym = {
            sym: sorted(set(children))
            for sym, children in children_by_sym.items()
        }
        z_chunks: List[torch.Tensor] = []
        sym_chunks: List[torch.Tensor] = []
        child_chunks: List[torch.Tensor] = []
        zp_chunks: List[torch.Tensor] = []
        log_psi_chunks: List[torch.Tensor] = []
        owner_group_chunks: List[torch.Tensor] = []
        edge_owner_group_chunks: List[torch.Tensor] = []
        edge_child_chunks: List[torch.Tensor] = []
        has_owner_prefix = False

        for owner_group, (sym, children_list) in enumerate(children_by_sym.items()):
            channel_z, channel_zp, channel_log_psi = self._hmm_channel_tensors[int(sym)]
            num_channels = int(channel_z.numel())
            if num_channels == 0:
                continue
            children = torch.tensor(children_list, dtype=torch.long, device=self.device)
            num_children = int(children.numel())
            num_rows = num_children * num_channels
            has_owner_prefix = has_owner_prefix or num_children > 1

            z_chunks.append(torch.repeat_interleave(channel_z, num_children))
            zp_chunks.append(torch.repeat_interleave(channel_zp, num_children))
            log_psi_chunks.append(torch.repeat_interleave(channel_log_psi, num_children))
            child_chunks.append(children.repeat(num_channels))
            sym_chunks.append(torch.full(
                (num_rows,),
                self.sym_to_code[int(sym)],
                dtype=torch.long,
                device=self.device,
            ))
            owner_group_chunks.append(torch.full(
                (num_rows,),
                int(owner_group),
                dtype=torch.long,
                device=self.device,
            ))
            edge_owner_group_chunks.append(torch.full(
                (num_children,),
                int(owner_group),
                dtype=torch.long,
                device=self.device,
            ))
            edge_child_chunks.append(children)

        if not z_chunks:
            return self._empty_q_transition_data()

        return TensorLayerQTransitions(
            z=torch.cat(z_chunks),
            sym_code=torch.cat(sym_chunks),
            child=torch.cat(child_chunks),
            zp=torch.cat(zp_chunks),
            log_psi=torch.cat(log_psi_chunks),
            owner_group=torch.cat(owner_group_chunks),
            edge_owner_group=torch.cat(edge_owner_group_chunks),
            edge_child=torch.cat(edge_child_chunks),
            num_owner_groups=len(children_by_sym),
            has_owner_prefix=has_owner_prefix,
        )

    def run(self) -> WeightedCountingContext:
        self.workload_stats = self._new_workload_stats()
        if self.device.type == "cuda":
            torch.cuda.synchronize(self.device)
            torch.cuda.reset_peak_memory_stats(self.device)
        start = time.perf_counter()
        runs: List[TensorWeightedRunData] = []
        for run_idx in range(self.nu):
            run = self._run_single(self.seed + 104729 * run_idx)
            if self.device.type == "cuda" and run_idx + 1 < self.nu and not run.failed:
                run.layers = [self._store_offloaded_layer(layer) for layer in run.layers]
                torch.cuda.empty_cache()
            runs.append(run)
        if self.device.type == "cuda":
            torch.cuda.synchronize(self.device)
            self.workload_stats.peak_gpu_allocated_bytes = int(
                torch.cuda.max_memory_allocated(self.device)
            )
            self.workload_stats.peak_gpu_reserved_bytes = int(
                torch.cuda.max_memory_reserved(self.device)
            )
        runtime_s = time.perf_counter() - start
        layers_stored_on_cpu = any(
            layer.log_p.device.type == "cpu"
            for run in runs
            for layer in run.layers
        )
        self.workload_stats.stored_occupied_bucket_rows = sum(
            layer.num_cache_rows
            for run in runs
            for layer in run.layers
        )
        indexed_layers = [
            layer
            for run in runs
            for layer in run.layers
            if layer.is_mask_indexed
        ]
        self.workload_stats.mask_id_layers = len(indexed_layers)
        self.workload_stats.mask_dictionary_entries = sum(
            int(layer.cache_mask_values.shape[0])
            for layer in indexed_layers
            if layer.cache_mask_values is not None
        )
        self.workload_stats.mask_dictionary_cells = sum(
            int(layer.cache_mask_values.numel())
            for layer in indexed_layers
            if layer.cache_mask_values is not None
        )
        self.workload_stats.mask_id_rows = sum(layer.num_cache_rows for layer in indexed_layers)
        return WeightedCountingContext(
            nfa=self.nfa,
            unfa=self.unfa,
            runs=runs,
            ns=self.ns,
            nt=self.nt,
            nu=self.nu,
            n=self.n,
            n_low=self.n_low,
            hidden_states=self.hidden,
            num_symbols=self.num_symbols,
            runtime_s=runtime_s,
            hyperparams=self.hyperparams,
            compute_device=str(self.device),
            layers_stored_on_cpu=layers_stored_on_cpu,
            workload_stats=self.workload_stats,
        )

    def _torch_generator(self, seed: int) -> torch.Generator:
        gen = torch.Generator(device=self.device)
        gen.manual_seed(int(seed) % (2**63 - 1))
        return gen

    def _project_cache_masks(
        self,
        *,
        layer_idx: int,
        next_masks: torch.Tensor,
        sym_codes: torch.Tensor,
    ) -> torch.Tensor:
        current_layout = self.mask_layouts[layer_idx]
        next_layout = self.mask_layouts[layer_idx + 1]
        masks = _as_mask_words(next_masks, next_layout).to(device=self.device)
        if masks.shape[0] == 0:
            return _empty_mask_words(self.device, current_layout.num_words)

        codes = sym_codes.to(device=self.device, dtype=torch.long)
        if int(codes.numel()) != int(masks.shape[0]):
            raise ValueError("one symbol code is required per cache row")
        width_next = len(self.unfa.layers[layer_idx + 1])
        code_bits = max(1, max(0, len(self.alphabet) - 1).bit_length())
        if next_layout.num_words == 1 and width_next + code_bits <= MASK_WORD_BITS:
            scalar_masks = masks[:, 0]
            keys = (codes << width_next) | scalar_masks
            unique, inverse = torch.unique(keys, sorted=True, return_inverse=True)
            unique_codes = unique >> width_next
            if width_next:
                unique_masks = (unique & ((1 << width_next) - 1)).reshape(-1, 1)
            else:
                unique_masks = torch.zeros_like(unique).reshape(-1, 1)
        else:
            keys = torch.cat((codes.unsqueeze(1), masks), dim=1)
            unique, inverse = torch.unique(keys, dim=0, sorted=True, return_inverse=True)
            unique_codes, unique_masks = unique[:, 0], unique[:, 1:]

        projected = torch.zeros(
            (unique_masks.shape[0], current_layout.num_words),
            dtype=torch.long,
            device=self.device,
        )
        for sym, sym_code in self.sym_to_code.items():
            positions = torch.nonzero(unique_codes == int(sym_code), as_tuple=False).squeeze(-1)
            if positions.numel() == 0:
                continue
            projected.index_copy_(0, positions, self._project_masks_for_symbol(
                layer_idx,
                int(sym),
                unique_masks.index_select(0, positions),
            ))
        return projected.index_select(0, inverse)

    def _project_masks_for_symbol(
        self,
        layer_idx: int,
        sym: int,
        masks: torch.Tensor,
    ) -> torch.Tensor:
        current_layout = self.mask_layouts[layer_idx]
        next_layout = self.mask_layouts[layer_idx + 1]
        mask_words = _as_mask_words(masks, next_layout).to(device=self.device)
        projected = torch.zeros(
            (mask_words.shape[0], current_layout.num_words),
            dtype=torch.long,
            device=self.device,
        )

        scalar_projection = self._projection_masks[layer_idx][int(sym)]
        if current_layout.num_words == 1 and next_layout.num_words == 1:
            scalar_masks = mask_words[:, 0]
            scalar_out = projected[:, 0]
            for child_idx, curr_mask in enumerate(
                scalar_projection.detach().cpu().tolist()
            ):
                if curr_mask:
                    scalar_out |= (
                        (scalar_masks >> int(child_idx)) & 1
                    ) * int(curr_mask)
            projected[:, 0] = scalar_out
            return projected

        current_groups = self._projection_word_groups[layer_idx][int(sym)]
        for current_col, next_word_masks in enumerate(current_groups):
            if not next_word_masks:
                continue
            hit = torch.zeros(
                (mask_words.shape[0],),
                dtype=torch.bool,
                device=self.device,
            )
            for next_word, next_bits in next_word_masks:
                hit |= (mask_words[:, int(next_word)] & int(next_bits)) != 0
            out_word, out_bit = current_layout.bit_location(current_col)
            projected[:, out_word] |= hit.to(dtype=torch.long) * (1 << out_bit)
        return projected

    def _build_sparse_projection_table(
        self,
        layer_idx: int,
        next_masks: torch.Tensor,
        *,
        next_mask_ids: Optional[torch.Tensor] = None,
        masks_are_unique: bool = False,
    ) -> Optional[TensorProjectionTable]:
        current_layout = self.mask_layouts[layer_idx]
        next_layout = self.mask_layouts[layer_idx + 1]
        mask_words = _as_mask_words(next_masks, next_layout).to(device=self.device)
        observed_ids = (
            next_mask_ids.to(device=self.device, dtype=torch.long)
            if next_mask_ids is not None
            else None
        )
        input_rows = int(observed_ids.numel()) if observed_ids is not None else int(mask_words.shape[0])
        if input_rows == 0:
            return None
        reuses_persistent_ids = bool(masks_are_unique and observed_ids is not None)
        self.workload_stats.projection_input_masks += input_rows
        min_table_cells = (
            (0 if reuses_persistent_ids else input_rows)
            + len(self.alphabet) * current_layout.num_words
        )
        if min_table_cells > self.sparse_projection_max_cells:
            self.workload_stats.projection_fallback_layers += 1
            self.workload_stats.projection_preintern_fallback_layers += 1
            return None
        worst_case_cells = input_rows * (
            next_layout.num_words + len(self.alphabet) * current_layout.num_words + 1
        )
        adaptive_intern = not masks_are_unique and worst_case_cells > self.sparse_projection_max_cells
        if adaptive_intern:
            intern_cells = input_rows * (next_layout.num_words + 1)
            if intern_cells > self.sparse_projection_intern_max_cells:
                self.workload_stats.projection_fallback_layers += 1
                self.workload_stats.projection_preintern_fallback_layers += 1
                return None
        if masks_are_unique:
            unique_masks = mask_words
            inverse = (
                observed_ids
                if observed_ids is not None
                else torch.arange(input_rows, dtype=torch.long, device=self.device)
            )
        else:
            if next_layout.num_words == 1:
                unique_scalar, entry_inverse = torch.unique(
                    mask_words[:, 0], sorted=True, return_inverse=True
                )
                unique_masks = unique_scalar.reshape(-1, 1)
            else:
                unique_masks, entry_inverse = torch.unique(
                    mask_words, dim=0, sorted=True, return_inverse=True
                )
            inverse = (
                entry_inverse.index_select(0, observed_ids)
                if observed_ids is not None
                else entry_inverse
            )
        table_cells = (
            int(unique_masks.shape[0])
            * len(self.alphabet)
            * current_layout.num_words
            + (0 if reuses_persistent_ids else int(inverse.numel()))
        )
        self.workload_stats.projection_unique_masks += int(unique_masks.shape[0])
        if table_cells > self.sparse_projection_max_cells:
            self.workload_stats.projection_fallback_layers += 1
            self.workload_stats.projection_postintern_fallback_layers += 1
            return None
        values = torch.empty(
            (
                len(self.alphabet),
                unique_masks.shape[0],
                current_layout.num_words,
            ),
            dtype=torch.long,
            device=self.device,
        )
        for sym, sym_code in self.sym_to_code.items():
            values[int(sym_code)] = self._project_masks_for_symbol(
                layer_idx,
                int(sym),
                unique_masks,
            )
        self.workload_stats.projection_table_layers += 1
        if adaptive_intern:
            self.workload_stats.projection_adaptive_intern_layers += 1
        self.workload_stats.projection_table_cells += int(table_cells)
        return TensorProjectionTable(
            bucket_mask_ids=inverse.to(dtype=torch.long),
            values=values,
        )

    def _use_mask_ids_for_projection(
        self,
        layer_idx: int,
        table: Optional[TensorProjectionTable],
    ) -> Optional[TensorProjectionTable]:
        if (
            table is None
            or not self.persistent_mask_ids
            or self.mask_layouts[layer_idx].num_words == 1
        ):
            return table
        assert table.values is not None
        flat = table.values.reshape(-1, table.values.shape[-1])
        intern_cells = int(flat.shape[0]) * (int(flat.shape[1]) + 1)
        if intern_cells > self.sparse_projection_intern_max_cells:
            return table
        if flat.shape[1] == 1:
            unique_scalar, inverse = torch.unique(
                flat[:, 0], sorted=True, return_inverse=True
            )
            values = unique_scalar.reshape(-1, 1)
        else:
            values, inverse = torch.unique(
                flat, dim=0, sorted=True, return_inverse=True
            )
        id_cells = int(values.numel() + inverse.numel())
        if id_cells > self.sparse_projection_max_cells:
            return table
        return TensorProjectionTable(
            bucket_mask_ids=table.bucket_mask_ids,
            values=None,
            projected_mask_ids=inverse.reshape(table.values.shape[:2]),
            current_mask_values=values,
        )

    def _pack_productive_mask_words(
        self,
        *,
        productive: torch.Tensor,
        layout: LayerMaskLayout,
    ) -> torch.Tensor:
        if productive.ndim != 2 or int(productive.shape[0]) != int(layout.width):
            raise ValueError("productive tensor does not match the layer width")
        hidden = int(productive.shape[1])
        packed = torch.zeros(
            (hidden, layout.num_words),
            dtype=torch.long,
            device=productive.device,
        )
        for word in range(layout.num_words):
            start = word * layout.word_bits
            stop = min(layout.width, start + layout.word_bits)
            if stop <= start:
                continue
            weights = self._mask_bit_weights[: stop - start]
            if weights.device != productive.device:
                weights = weights.to(device=productive.device)
            packed[:, word] = (
                productive[start:stop].transpose(0, 1).to(dtype=torch.long)
                * weights.unsqueeze(0)
            ).sum(dim=1)
        return packed

    def _pack_successor_mask_words(
        self,
        *,
        trans: TensorLayerQTransitions,
        layout: LayerMaskLayout,
    ) -> torch.Tensor:
        packed = torch.zeros(
            (int(trans.num_owner_groups), layout.num_words),
            dtype=torch.long,
            device=self.device,
        )
        if trans.edge_child.numel() == 0:
            return packed
        child_words = torch.div(
            trans.edge_child,
            int(layout.word_bits),
            rounding_mode="floor",
        )
        child_bits = trans.edge_child.remainder(int(layout.word_bits))
        bit_values = torch.bitwise_left_shift(
            torch.ones_like(child_bits, dtype=torch.long),
            child_bits,
        )
        linear = trans.edge_owner_group * int(layout.num_words) + child_words
        flat = torch.zeros(
            (int(trans.num_owner_groups) * layout.num_words,),
            dtype=torch.long,
            device=self.device,
        )
        flat.scatter_add_(0, linear.to(dtype=torch.long), bit_values)
        return flat.reshape(int(trans.num_owner_groups), layout.num_words)

    def _candidate_owner_mask_words(
        self,
        *,
        candidate_zp: torch.Tensor,
        candidate_owner_group: torch.Tensor,
        candidate_child: torch.Tensor,
        productive_words: torch.Tensor,
        successor_words: torch.Tensor,
        layout: LayerMaskLayout,
    ) -> torch.Tensor:
        rows = int(candidate_zp.numel())
        if not (
            int(candidate_owner_group.numel()) == rows
            and int(candidate_child.numel()) == rows
        ):
            raise ValueError("canonical-owner candidate tensors must have equal length")
        if rows == 0:
            return _empty_mask_words(self.device, layout.num_words)

        productive = productive_words.index_select(
            0,
            candidate_zp.to(dtype=torch.long),
        )
        successors = successor_words.index_select(
            0,
            candidate_owner_group.to(dtype=torch.long),
        )
        child_bit = candidate_child.remainder(int(layout.word_bits))
        prefix_mask = torch.bitwise_left_shift(
            torch.ones_like(child_bit, dtype=torch.long),
            child_bit,
        ) - 1

        if layout.num_words == 1:
            return (
                productive[:, 0]
                & successors[:, 0]
                & prefix_mask
            ).reshape(-1, 1)

        child_word = torch.div(
            candidate_child,
            int(layout.word_bits),
            rounding_mode="floor",
        )
        owner_words = productive & successors
        for word in range(layout.num_words):
            allowed = torch.where(
                child_word > int(word),
                torch.full_like(child_word, MASK_WORD_MAX),
                torch.where(
                    child_word == int(word),
                    prefix_mask,
                    torch.zeros_like(child_word),
                ),
            )
            owner_words[:, word] &= allowed
        return owner_words

    def _owner_words_eligible(
        self,
        *,
        cache_words: torch.Tensor,
        candidate_owner_words: torch.Tensor,
        expanded_candidate: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        rows = int(cache_words.shape[0])
        if rows == 0:
            return torch.ones((0,), dtype=torch.bool, device=self.device)
        if expanded_candidate is None:
            if int(candidate_owner_words.shape[0]) != rows:
                raise ValueError("one owner mask is required per cache row")
            if int(cache_words.shape[1]) != int(candidate_owner_words.shape[1]):
                raise ValueError("cache and canonical-owner word counts must match")
            if int(cache_words.shape[1]) == 1:
                return (cache_words[:, 0] & candidate_owner_words[:, 0]) == 0
            return ~torch.any((cache_words & candidate_owner_words) != 0, dim=1)

        if int(expanded_candidate.numel()) != rows:
            raise ValueError("one expanded candidate is required per cache row")
        if int(cache_words.shape[1]) != int(candidate_owner_words.shape[1]):
            raise ValueError("cache and canonical-owner word counts must match")
        expanded_candidate = expanded_candidate.to(dtype=torch.long)
        if int(cache_words.shape[1]) == 1:
            owner_word = candidate_owner_words[:, 0].index_select(
                0,
                expanded_candidate,
            )
            return (cache_words[:, 0] & owner_word) == 0

        eligible = torch.ones((rows,), dtype=torch.bool, device=cache_words.device)
        for word in range(int(cache_words.shape[1])):
            owner_word = candidate_owner_words[:, word].index_select(
                0,
                expanded_candidate,
            )
            eligible &= (cache_words[:, word] & owner_word) == 0
        return eligible

    def _empty_layer(self, width: int) -> TensorWeightedLayerData:
        layout = LayerMaskLayout(int(width))
        return TensorWeightedLayerData(
            productive=torch.zeros((width, self.hidden), dtype=torch.bool, device=self.device),
            log_p=torch.full((width, self.hidden), float("-inf"), dtype=torch.float32, device=self.device),
            log_w_hat=torch.full((width, self.hidden), float("-inf"), dtype=torch.float32, device=self.device),
            starts=torch.zeros((width, self.hidden), dtype=torch.long, device=self.device),
            ends=torch.zeros((width, self.hidden), dtype=torch.long, device=self.device),
            batch_ids=_empty_long(self.device),
            cache_rows=_empty_mask_words(self.device, layout.num_words),
            multiplicities=_empty_long(self.device),
            block_totals=torch.zeros(
                (width, self.hidden, self.nt),
                dtype=torch.long,
                device=self.device,
            ),
            mask_width=int(width),
        )

    def _terminal_layer(self) -> TensorWeightedLayerData:
        depth = len(self.unfa.layers) - 1
        width = len(self.unfa.layers[depth])
        data = self._empty_layer(width)
        terminal_cols = [self.unfa.col_index[depth][node] for node in self.unfa.finals if node in self.unfa.col_index[depth]]
        if not terminal_cols:
            return data

        batch_chunks: List[torch.Tensor] = []
        cache_chunks: List[torch.Tensor] = []
        count_chunks: List[torch.Tensor] = []
        offset = 0
        base_batches = torch.arange(self.nt, dtype=torch.long, device=self.device)
        base_counts = torch.full(
            (self.nt,),
            self.ns,
            dtype=torch.long,
            device=self.device,
        )
        layout = self.mask_layouts[depth]
        terminal_mask = _mask_words_from_indices(
            terminal_cols,
            layout,
            device=self.device,
        )
        terminal_masks = terminal_mask.unsqueeze(0).expand(self.nt, -1).clone()
        for col in terminal_cols:
            for z in range(self.hidden):
                data.productive[col, z] = True
                data.starts[col, z] = offset
                data.ends[col, z] = offset + self.nt
                data.log_p[col, z] = 0.0
                data.log_w_hat[col, z] = 0.0
                data.block_totals[col, z] = base_counts
                batch_chunks.append(base_batches)
                cache_chunks.append(terminal_masks)
                count_chunks.append(base_counts)
                offset += self.nt

        data.batch_ids = torch.cat(batch_chunks) if batch_chunks else _empty_long(self.device)
        if self.persistent_mask_ids and layout.num_words > 1 and cache_chunks:
            data.set_indexed_cache(
                terminal_mask.reshape(1, -1),
                torch.zeros((data.batch_ids.numel(),), dtype=torch.long, device=self.device),
            )
        else:
            data.cache_rows = (
                torch.cat(cache_chunks, dim=0)
                if cache_chunks
                else _empty_mask_words(self.device, layout.num_words)
            )
        data.multiplicities = torch.cat(count_chunks) if count_chunks else _empty_long(self.device)
        data.num_occurrences = len(terminal_cols) * self.hidden * self.gamma
        return data

    @torch.inference_mode()
    def _run_single(self, seed: int) -> TensorWeightedRunData:
        if self.cpu_offload_layers:
            return self._run_single_cpu_offload(seed)
        torch.manual_seed(int(seed) % (2**63 - 1))
        if self.device.type == "cuda":
            torch.cuda.manual_seed_all(int(seed) % (2**63 - 1))
        gen = self._torch_generator(seed + 0x9E3779B97F4A7C15)
        depth = len(self.unfa.layers) - 1
        layers: List[TensorWeightedLayerData] = [self._empty_layer(len(layer)) for layer in self.unfa.layers]
        layers[depth] = self._terminal_layer()
        total_samples = layers[depth].num_occurrences
        if self.theta is not None and total_samples >= self.theta:
            return TensorWeightedRunData(layers=[], failed=True)

        try:
            for layer_idx in range(depth - 1, -1, -1):
                layers[layer_idx] = self._estimate_layer(
                    layer_idx,
                    layers[layer_idx + 1],
                    gen,
                    samples_before=total_samples,
                )
                total_samples += layers[layer_idx].num_occurrences
                self._offload_completed_layers_if_needed(layers, first_index=layer_idx + 1)
        except _SampleBudgetExceeded:
            return TensorWeightedRunData(layers=[], failed=True)
        return TensorWeightedRunData(layers=layers)

    @torch.inference_mode()
    def _run_single_cpu_offload(self, seed: int) -> TensorWeightedRunData:
        torch.manual_seed(int(seed) % (2**63 - 1))
        if self.device.type == "cuda":
            torch.cuda.manual_seed_all(int(seed) % (2**63 - 1))
        gen = self._torch_generator(seed + 0x9E3779B97F4A7C15)
        depth = len(self.unfa.layers) - 1
        stored_layers: List[Optional[TensorWeightedLayerData]] = [
            None for _ in self.unfa.layers
        ]

        next_layer = self._terminal_layer()
        total_samples = next_layer.num_occurrences
        if self.theta is not None and total_samples >= self.theta:
            return TensorWeightedRunData(layers=[], failed=True)

        try:
            for layer_idx in range(depth - 1, -1, -1):
                current_layer = self._estimate_layer(
                    layer_idx,
                    next_layer,
                    gen,
                    samples_before=total_samples,
                )
                total_samples += current_layer.num_occurrences
                stored_layers[layer_idx + 1] = self._store_offloaded_layer(next_layer)
                del next_layer
                next_layer = current_layer
        except _SampleBudgetExceeded:
            return TensorWeightedRunData(layers=[], failed=True)

        stored_layers[0] = self._store_offloaded_layer(next_layer)
        del next_layer
        if any(layer is None for layer in stored_layers):
            raise AssertionError("CPU-offloaded weighted run has a missing layer")
        return TensorWeightedRunData(
            layers=[layer for layer in stored_layers if layer is not None]
        )

    def _store_offloaded_layer(self, layer: TensorWeightedLayerData) -> TensorWeightedLayerData:
        return layer.to_device("cpu")

    def _offload_completed_layers_if_needed(
        self,
        layers: List[TensorWeightedLayerData],
        *,
        first_index: int,
    ) -> None:
        limit = self.gpu_layer_storage_limit
        if limit is None or torch.cuda.memory_allocated(self.device) <= limit:
            return
        for layer_idx in range(int(first_index), len(layers)):
            if layers[layer_idx].log_p.device.type == "cuda":
                layers[layer_idx] = self._store_offloaded_layer(layers[layer_idx])
        torch.cuda.empty_cache()

    def _append_q_chunk(
        self,
        *,
        layer_idx: int,
        out: TensorWeightedLayerData,
        q_idx: int,
        trans: TensorLayerQTransitions,
        next_layer: TensorWeightedLayerData,
        sampled_idx: torch.Tensor,
        child_starts_all: torch.Tensor,
        child_ends_all: torch.Tensor,
        child_log_p_all: torch.Tensor,
        log_rho: torch.Tensor,
        projection_table: Optional[TensorProjectionTable],
        productive_words: Optional[torch.Tensor],
        successor_words: torch.Tensor,
        expanded_bucket_count: int,
        max_child_multiplicity: int,
        raw_batches: List[torch.Tensor],
        raw_cache: List[torch.Tensor],
        raw_counts: List[torch.Tensor],
        offset: int,
        gen: torch.Generator,
    ) -> int:
        self.workload_stats.expanded_candidate_rows += int(expanded_bucket_count)
        starts = child_starts_all.index_select(0, sampled_idx)
        ends = child_ends_all.index_select(0, sampled_idx)
        lengths = (ends - starts).to(dtype=torch.long)
        z_vals = trans.z.index_select(0, sampled_idx)
        log_psi = trans.log_psi.index_select(0, sampled_idx)
        child_log_p = child_log_p_all.index_select(0, sampled_idx)
        sampled_zp = trans.zp.index_select(0, sampled_idx)
        next_layout = self.mask_layouts[layer_idx + 1]
        candidate_owner_words: Optional[torch.Tensor] = None
        has_competing_owner = False
        if trans.has_owner_prefix:
            if productive_words is None:
                raise AssertionError("nontrivial ownership is missing productivity masks")
            candidate_owner_words = self._candidate_owner_mask_words(
                candidate_zp=sampled_zp,
                candidate_owner_group=trans.owner_group.index_select(0, sampled_idx),
                candidate_child=trans.child.index_select(0, sampled_idx),
                productive_words=productive_words,
                successor_words=successor_words,
                layout=next_layout,
            )
            has_competing_owner = bool(candidate_owner_words.any().item())

        bucket_idx, expanded_cand = _expand_ranges_with_owners(
            starts,
            lengths,
            total=expanded_bucket_count,
        )
        if bucket_idx.numel() == 0:
            return offset

        cand_cache: Optional[torch.Tensor] = None
        if has_competing_owner:
            if candidate_owner_words is None:
                raise AssertionError("nontrivial ownership is missing its masks")
            owner_cache = next_layer.gather_cache_rows(bucket_idx)
            eligible = self._owner_words_eligible(
                cache_words=owner_cache,
                candidate_owner_words=candidate_owner_words,
                expanded_candidate=expanded_cand,
            )
            bucket_idx = bucket_idx[eligible]
            expanded_cand = expanded_cand[eligible]
            if projection_table is None:
                cand_cache = owner_cache[eligible]

        cand_z = z_vals.index_select(0, expanded_cand)
        keep_log = log_rho.index_select(0, cand_z)
        keep_log += log_psi.index_select(0, expanded_cand)
        keep_log -= child_log_p.index_select(0, expanded_cand)
        cand_counts = _thin_multiplicities(
            next_layer.multiplicities.index_select(0, bucket_idx),
            torch.exp(torch.clamp(keep_log, max=0.0)),
            gen=gen,
            max_count_bound=max_child_multiplicity,
        )
        nonzero = cand_counts > 0
        cand_counts = cand_counts[nonzero]
        bucket_idx = bucket_idx[nonzero]
        expanded_cand = expanded_cand[nonzero]
        cand_z = cand_z[nonzero]
        if cand_counts.numel() == 0:
            return offset

        self.workload_stats.post_first_thinning_rows += int(cand_counts.numel())
        cand_batches = next_layer.batch_ids.index_select(0, bucket_idx)
        sym_codes = trans.sym_code.index_select(0, sampled_idx)
        cand_sym_codes = sym_codes.index_select(0, expanded_cand)
        if projection_table is None:
            if cand_cache is None:
                cand_cache = next_layer.gather_cache_rows(bucket_idx)
            else:
                cand_cache = cand_cache[nonzero]
            projected_cache = self._project_cache_masks(
                layer_idx=layer_idx,
                next_masks=cand_cache,
                sym_codes=cand_sym_codes,
            )
        else:
            projection_pos = projection_table.bucket_mask_ids.index_select(
                0,
                bucket_idx,
            )
            if projection_table.uses_mask_ids:
                assert projection_table.projected_mask_ids is not None
                input_mask_count = int(projection_table.projected_mask_ids.shape[1])
                projection_key = (
                    cand_sym_codes.to(dtype=torch.long) * input_mask_count
                    + projection_pos
                )
                projected_cache = projection_table.projected_mask_ids.reshape(-1).index_select(
                    0, projection_key
                )
            else:
                assert projection_table.values is not None
                projected_cache = projection_table.values[
                    cand_sym_codes.to(dtype=torch.long), projection_pos
                ]
        if projection_table is not None and projection_table.uses_mask_ids:
            assert projection_table.current_mask_values is not None
            self.workload_stats.scalar_id_coalesce_calls += 1
            self.workload_stats.scalar_id_coalesce_input_rows += int(cand_counts.numel())
            cand_z, cand_batches, projected_cache, cand_counts = _coalesce_bucket_mask_ids(
                cand_z,
                cand_batches,
                projected_cache,
                cand_counts,
                num_segments=self.hidden,
                nt=self.nt,
                num_masks=int(projection_table.current_mask_values.shape[0]),
            )
        else:
            cand_z, cand_batches, projected_cache, cand_counts = _coalesce_buckets(
                cand_z,
                cand_batches,
                projected_cache,
                cand_counts,
                num_segments=self.hidden,
                nt=self.nt,
                cache_bits=len(self.unfa.layers[layer_idx]),
                assume_positive=True,
            )
        self.workload_stats.coalesced_rows += int(cand_counts.numel())

        med_raw = _median_raw_by_segment(
            cand_batches,
            cand_z,
            cand_counts,
            num_segments=self.hidden,
            ns=self.ns,
            nt=self.nt,
        )
        positive = (med_raw > 0.0) & torch.isfinite(log_rho)

        log_w_hat = torch.full_like(log_rho, float("-inf"))
        log_w_hat[positive] = (
            torch.log(med_raw[positive]) - log_rho[positive]
        ).to(dtype=log_w_hat.dtype)
        log_p = log_rho.clone()
        log_p[positive] = torch.minimum(log_rho[positive], -log_w_hat[positive])
        out.log_p[q_idx, positive] = log_p[positive]
        out.log_w_hat[q_idx, positive] = log_w_hat[positive]

        cand_counts = _thin_multiplicities(
            cand_counts,
            torch.exp(torch.clamp(
                log_p.index_select(0, cand_z) - log_rho.index_select(0, cand_z),
                max=0.0,
            )),
            gen=gen,
        )
        nonzero = cand_counts > 0
        cand_z = cand_z[nonzero]
        cand_batches = cand_batches[nonzero]
        projected_cache = projected_cache[nonzero]
        cand_counts = cand_counts[nonzero]
        if cand_counts.numel() == 0:
            return offset

        self.workload_stats.post_second_thinning_rows += int(cand_counts.numel())

        counts = torch.bincount(cand_z, minlength=self.hidden)
        nonzero = counts > 0
        cumulative = torch.cumsum(counts, dim=0)
        starts_out = cumulative - counts + int(offset)
        ends_out = cumulative + int(offset)
        out.starts[q_idx, nonzero] = starts_out[nonzero]
        out.ends[q_idx, nonzero] = ends_out[nonzero]
        block_linear = cand_z * int(self.nt) + cand_batches.to(dtype=torch.long)
        block_counts = torch.zeros(
            (self.hidden * self.nt,),
            dtype=torch.long,
            device=self.device,
        )
        block_counts.scatter_add_(0, block_linear, cand_counts)
        out.block_totals[q_idx] += block_counts.reshape(self.hidden, self.nt)
        out.num_occurrences += int(cand_counts.sum().item())
        raw_batches.append(cand_batches)
        raw_cache.append(projected_cache)
        raw_counts.append(cand_counts)
        return offset + int(cand_counts.numel())

    def _estimate_layer(
        self,
        layer_idx: int,
        next_layer: TensorWeightedLayerData,
        gen: torch.Generator,
        *,
        samples_before: int,
    ) -> TensorWeightedLayerData:
        width = len(self.unfa.layers[layer_idx])
        out = self._empty_layer(width)
        raw_batches: List[torch.Tensor] = []
        raw_cache: List[torch.Tensor] = []
        raw_counts: List[torch.Tensor] = []
        offset = 0

        current_layout = self.mask_layouts[layer_idx]
        next_layout = self.mask_layouts[layer_idx + 1]
        max_child_multiplicity = (
            int(next_layer.block_totals.max().item())
            if next_layer.block_totals.numel()
            else 0
        )
        bucket_budget = max(
            1,
            self.max_expand_rows
            // max(1, current_layout.num_words + next_layout.num_words),
        )
        next_mask_values, next_mask_ids, masks_are_unique = next_layer.projection_source()
        projection_table = self._build_sparse_projection_table(
            layer_idx,
            next_mask_values,
            next_mask_ids=next_mask_ids,
            masks_are_unique=masks_are_unique,
        )
        projection_table = self._use_mask_ids_for_projection(layer_idx, projection_table)
        productive_words = (
            self._pack_productive_mask_words(
                productive=next_layer.productive,
                layout=next_layout,
            )
            if any(
                trans.has_owner_prefix
                for trans in self._q_transitions_by_layer[layer_idx]
            )
            else None
        )

        for q_idx, trans in enumerate(self._q_transitions_by_layer[layer_idx]):
            if trans.z.numel() == 0:
                continue
            successor_words = self._successor_mask_words_by_layer[layer_idx][q_idx]

            child_starts_all = next_layer.starts[trans.child, trans.zp]
            child_ends_all = next_layer.ends[trans.child, trans.zp]
            child_log_p_all = next_layer.log_p[trans.child, trans.zp]
            child_productive_all = next_layer.productive[trans.child, trans.zp]
            lengths_all = (child_ends_all - child_starts_all).to(dtype=torch.long)
            if bool((child_productive_all & ~torch.isfinite(child_log_p_all)).any().item()):
                raise AssertionError("productive child is missing a finite sampling rate")
            if not bool(child_productive_all.any().item()):
                continue

            log_rho = torch.full((self.hidden,), float("inf"), dtype=torch.float32, device=self.device)
            productive_idx = torch.nonzero(child_productive_all, as_tuple=False).squeeze(-1)
            productive_z = trans.z.index_select(0, productive_idx)
            productive_rates = child_log_p_all.index_select(0, productive_idx) - trans.log_psi.index_select(
                0, productive_idx
            )
            log_rho.scatter_reduce_(0, productive_z, productive_rates, reduce="amin", include_self=True)
            q_productive = torch.isfinite(log_rho)
            out.productive[q_idx] = q_productive
            out.log_p[q_idx, q_productive] = log_rho[q_productive]

            has_samples = child_productive_all & (lengths_all > 0)
            sampled_lengths = torch.where(has_samples, lengths_all, torch.zeros_like(lengths_all))
            per_z_buckets = torch.zeros((self.hidden,), dtype=torch.long, device=self.device)
            per_z_buckets.scatter_add_(0, trans.z, sampled_lengths)
            per_z_cpu = [int(x) for x in per_z_buckets.detach().cpu().tolist()]

            z0 = 0
            while z0 < self.hidden:
                while z0 < self.hidden and per_z_cpu[z0] == 0:
                    z0 += 1
                if z0 >= self.hidden:
                    break

                total_buckets = 0
                z1 = z0
                while z1 < self.hidden:
                    next_buckets = per_z_cpu[z1]
                    if total_buckets > 0 and total_buckets + next_buckets > bucket_budget:
                        break
                    total_buckets += next_buckets
                    z1 += 1
                    if total_buckets >= bucket_budget:
                        break
                if z1 == z0:
                    z1 = z0 + 1

                chunk_mask = has_samples & (trans.z >= z0) & (trans.z < z1)
                sampled_idx = torch.nonzero(chunk_mask, as_tuple=False).squeeze(-1)
                if sampled_idx.numel() > 0:
                    offset = self._append_q_chunk(
                        layer_idx=layer_idx,
                        out=out,
                        q_idx=q_idx,
                        trans=trans,
                        next_layer=next_layer,
                        sampled_idx=sampled_idx,
                        child_starts_all=child_starts_all,
                        child_ends_all=child_ends_all,
                        child_log_p_all=child_log_p_all,
                        log_rho=log_rho,
                        projection_table=projection_table,
                        productive_words=productive_words,
                        successor_words=successor_words,
                        expanded_bucket_count=total_buckets,
                        max_child_multiplicity=max_child_multiplicity,
                        raw_batches=raw_batches,
                        raw_cache=raw_cache,
                        raw_counts=raw_counts,
                        offset=offset,
                        gen=gen,
                    )
                z0 = z1

            if self.theta is not None and int(samples_before) + out.num_occurrences >= self.theta:
                raise _SampleBudgetExceeded

        if offset == 0:
            return out

        out.batch_ids = torch.cat(raw_batches).to(dtype=torch.long)
        combined_cache = torch.cat(raw_cache, dim=0).to(dtype=torch.long)
        if projection_table is not None and projection_table.uses_mask_ids:
            assert projection_table.current_mask_values is not None
            values, ids = _compact_mask_ids(
                projection_table.current_mask_values,
                combined_cache,
            )
            out.set_indexed_cache(values, ids)
        else:
            out.cache_rows = combined_cache
        out.multiplicities = torch.cat(raw_counts).to(dtype=torch.long)
        return out


class ActivePrefixEstimator:
    def __init__(self, ctx: WeightedCountingContext):
        self.ctx = ctx
        if ctx.compute_device is not None:
            self.compute_device = torch.device(ctx.compute_device)
        elif ctx.runs:
            self.compute_device = ctx.runs[0].layers[0].log_p.device
        else:
            self.compute_device = torch.device("cpu")
        self._states_by_rank = sorted(list(ctx.nfa.states), key=ctx.nfa.rank)
        self._state_to_bit = {
            state: 1 << idx for idx, state in enumerate(self._states_by_rank)
        }
        self._final_mask = self._active_to_mask(ctx.nfa.finals)
        self._advance_masks: Dict[int, List[int]] = {}
        for sym in ctx.nfa.alphabet:
            masks: List[int] = []
            for state in self._states_by_rank:
                dsts: Set[State] = set(ctx.nfa.trans[state].get(int(sym), ()))
                dsts.update(ctx.nfa.any_trans.get(state, ()))
                masks.append(self._active_to_mask(dsts))
            self._advance_masks[int(sym)] = masks
        self._advance_cache: Dict[Tuple[int, int], int] = {}
        self._intersection_cache: Dict[Tuple[int, int, int], bool] = {}

    def _layer_datas_for_compute(self, layer: int) -> Iterator[Optional[TensorWeightedLayerData]]:
        for run in self.ctx.runs:
            if not (0 <= layer < len(run.layers)):
                yield None
                continue
            yield run.layers[layer].to_device(self.compute_device)

    def _suffix_languages_intersect(
        self,
        layer: int,
        left_col: int,
        right_col: int,
    ) -> bool:
        depth = len(self.ctx.unfa.layers) - 1
        if not (0 <= layer <= depth):
            return True
        width = len(self.ctx.unfa.layers[layer])
        if not (0 <= left_col < width and 0 <= right_col < width):
            return True
        lo, hi = sorted((int(left_col), int(right_col)))
        key = (int(layer), lo, hi)
        cached = self._intersection_cache.get(key)
        if cached is not None:
            return cached

        left_node = self.ctx.unfa.layers[layer][lo]
        right_node = self.ctx.unfa.layers[layer][hi]
        if layer == depth:
            finals = set(self.ctx.unfa.finals)
            result = left_node in finals and right_node in finals
            self._intersection_cache[key] = result
            return result

        left_succ = self.ctx.unfa.succ.get(left_node, {})
        right_succ = self.ctx.unfa.succ.get(right_node, {})
        next_index = self.ctx.unfa.col_index[layer + 1]
        for sym in left_succ.keys() & right_succ.keys():
            for left_child in left_succ.get(sym, ()):
                left_next = next_index.get(left_child)
                if left_next is None:
                    continue
                for right_child in right_succ.get(sym, ()):
                    right_next = next_index.get(right_child)
                    if right_next is None:
                        continue
                    if self._suffix_languages_intersect(
                        layer + 1,
                        int(left_next),
                        int(right_next),
                    ):
                        self._intersection_cache[key] = True
                        return True
        self._intersection_cache[key] = False
        return False

    def _active_to_mask(self, active: Iterable[State]) -> int:
        mask = 0
        for state in active:
            bit = self._state_to_bit.get(state)
            if bit is not None:
                mask |= int(bit)
        return mask

    def _mask_to_active(self, active_mask: int) -> Set[State]:
        active: Set[State] = set()
        bits = int(active_mask)
        while bits:
            lsb = bits & -bits
            idx = lsb.bit_length() - 1
            if idx < len(self._states_by_rank):
                active.add(self._states_by_rank[idx])
            bits ^= lsb
        return active

    def _advance_mask(self, active_mask: int, sym: int) -> int:
        active_mask = int(active_mask)
        sym = int(sym)
        cache_key = (active_mask, sym)
        cached = self._advance_cache.get(cache_key)
        if cached is not None:
            return cached

        per_state_masks = self._advance_masks.get(sym)
        if per_state_masks is None:
            self._advance_cache[cache_key] = 0
            return 0

        nxt = 0
        bits = active_mask
        while bits:
            lsb = bits & -bits
            idx = lsb.bit_length() - 1
            if idx < len(per_state_masks):
                nxt |= per_state_masks[idx]
            bits ^= lsb
        self._advance_cache[cache_key] = nxt
        return nxt

    def _active_nodes_from_mask(self, active_mask: int, layer: int) -> List[int]:
        if layer < 0 or layer >= len(self.ctx.unfa.col_index):
            return []
        col_index = self.ctx.unfa.col_index[layer]
        nodes: List[int] = []
        bits = int(active_mask)
        while bits:
            lsb = bits & -bits
            idx = lsb.bit_length() - 1
            if idx < len(self._states_by_rank):
                col = col_index.get((layer, self._states_by_rank[idx]))
                if col is not None:
                    nodes.append(int(col))
            bits ^= lsb
        return nodes

    def _active_nodes_are_pairwise_disjoint(self, active_nodes: Sequence[int], layer: int) -> bool:
        if len(active_nodes) <= 1:
            return True
        if layer < 0 or layer >= len(self.ctx.unfa.layers):
            return False
        try:
            for left_pos, left_col in enumerate(active_nodes):
                for right_col in active_nodes[left_pos + 1:]:
                    if self._suffix_languages_intersect(
                        layer,
                        int(left_col),
                        int(right_col),
                    ):
                        return False
        except RecursionError:
            return False
        return True

    def initial_active_mask(self) -> int:
        return self._active_to_mask(self.ctx.nfa.initials)

    def advance_active_mask(self, active_mask: int, sym: int) -> int:
        return self._advance_mask(active_mask, int(sym))

    def mask_is_accepting(self, active_mask: int) -> bool:
        return (int(active_mask) & self._final_mask) != 0

    def advance(self, active: Iterable[State], sym: int) -> Set[State]:
        return self._mask_to_active(self._advance_mask(self._active_to_mask(active), int(sym)))

    def estimate_log_w_run_vectors(
        self,
        *,
        active_by_key: Dict[int, Set[int]],
        remaining: int,
    ) -> Dict[int, torch.Tensor]:
        key_to_mask = {
            key: self._active_to_mask(active)
            for key, active in active_by_key.items()
        }
        return self._estimate_log_w_run_vectors_tensor_masks(
            key_to_mask=key_to_mask,
            remaining=remaining,
        )

    def estimate_log_w_run_vectors_from_masks(
        self,
        *,
        active_mask_by_key: Dict[int, int],
        remaining: int,
    ) -> Dict[int, torch.Tensor]:
        return self._estimate_log_w_run_vectors_tensor_masks(
            key_to_mask=active_mask_by_key,
            remaining=remaining,
        )

    def _estimate_log_w_run_vectors_tensor_masks(
        self,
        *,
        key_to_mask: Dict[int, int],
        remaining: int,
    ) -> Dict[int, torch.Tensor]:
        device = self.compute_device
        num_runs = len(self.ctx.runs)
        if num_runs == 0:
            raise RuntimeError("weighted counting context has no outer repetitions")
        unique_masks = list(dict.fromkeys(key_to_mask.values()))
        if remaining < 0:
            return {
                key: torch.full(
                    (num_runs, self.ctx.hidden_states),
                    float("-inf"),
                    dtype=torch.float64,
                    device=device,
                )
                for key in key_to_mask
            }
        if remaining == 0:
            final_by_mask = {
                mask: (
                    torch.zeros(
                        (num_runs, self.ctx.hidden_states),
                        dtype=torch.float64,
                        device=device,
                    )
                    if (int(mask) & self._final_mask) != 0
                    else torch.full(
                        (num_runs, self.ctx.hidden_states),
                        float("-inf"),
                        dtype=torch.float64,
                        device=device,
                    )
                )
                for mask in unique_masks
            }
            return {
                key: final_by_mask[mask]
                for key, mask in key_to_mask.items()
            }

        layer = int(self.ctx.n - remaining)
        by_mask: Dict[int, List[torch.Tensor]] = {mask: [] for mask in unique_masks}
        for layer_data in self._layer_datas_for_compute(layer):
            for mask in unique_masks:
                by_mask[mask].append(
                    self._estimate_one_tensor_run_log_vector_mask(
                        layer_data=layer_data,
                        active_mask=mask,
                        layer=layer,
                    )
                )
        final_by_mask = {
            mask: torch.stack(values, dim=0)
            for mask, values in by_mask.items()
        }
        return {
            key: final_by_mask[mask]
            for key, mask in key_to_mask.items()
        }

    def _estimate_one_tensor_run_log_vector_mask(
        self,
        *,
        layer_data: Optional[TensorWeightedLayerData],
        active_mask: int,
        layer: int,
    ) -> torch.Tensor:
        if layer_data is None:
            return torch.full(
                (self.ctx.hidden_states,),
                float("-inf"),
                dtype=torch.float64,
                device=self.compute_device,
            )
        device = layer_data.log_p.device
        result = torch.full(
            (self.ctx.hidden_states,),
            float("-inf"),
            dtype=torch.float64,
            device=device,
        )
        active_nodes = self._active_nodes_from_mask(active_mask, layer)
        if not active_nodes:
            return result

        node_tensor = torch.tensor(active_nodes, dtype=torch.long, device=device)
        starts = layer_data.starts.index_select(0, node_tensor)
        ends = layer_data.ends.index_select(0, node_tensor)
        lengths = (ends - starts).to(dtype=torch.long)
        log_p = layer_data.log_p.index_select(0, node_tensor)
        productive = layer_data.productive.index_select(0, node_tensor)
        if bool((productive & ~torch.isfinite(log_p)).any().item()):
            raise AssertionError("productive active state is missing a finite sampling rate")
        if not bool(productive.any().item()):
            return result

        log_p64 = log_p.to(dtype=torch.float64)
        masked_log_p = torch.where(
            productive,
            log_p64,
            torch.full_like(log_p64, float("inf")),
        )
        log_rho = masked_log_p.min(dim=0).values
        has_samples = productive & (lengths > 0)
        disjoint = self._active_nodes_are_pairwise_disjoint(active_nodes, layer)
        layer_layout = LayerMaskLayout(len(self.ctx.unfa.layers[layer]))
        kept_by_block = torch.zeros(
            (self.ctx.hidden_states, self.ctx.nt),
            dtype=torch.long,
            device=device,
        )
        prev_words = torch.zeros(
            (self.ctx.hidden_states, layer_layout.num_words),
            dtype=torch.long,
            device=device,
        )
        has_previous = False

        for active_pos in range(len(active_nodes)):
            active_word, active_bit = layer_layout.bit_location(
                int(active_nodes[active_pos])
            )
            productive_hidden = productive[active_pos]
            eligible_totals: Optional[torch.Tensor] = None
            if bool(has_samples[active_pos].any().item()):
                if disjoint or not has_previous:
                    eligible_totals = layer_data.block_totals[
                        active_nodes[active_pos]
                    ].clone()
                else:
                    sampled_z = torch.nonzero(
                        has_samples[active_pos],
                        as_tuple=False,
                    ).squeeze(-1)
                    starts_z = starts[active_pos].index_select(0, sampled_z)
                    lengths_z = lengths[active_pos].index_select(0, sampled_z)
                    sample_idx, expanded_local = _expand_ranges_with_owners(
                        starts_z,
                        lengths_z,
                    )
                    if sample_idx.numel() > 0:
                        row_z = sampled_z.index_select(0, expanded_local)
                        cache_words = layer_data.gather_cache_rows(sample_idx)
                        owner_words = prev_words.index_select(0, row_z)
                        eligible = (
                            (cache_words & owner_words) == 0
                        ).all(dim=1)
                        if bool(eligible.any().item()):
                            sample_idx = sample_idx[eligible]
                            row_z = row_z[eligible]
                            batches = layer_data.batch_ids.index_select(0, sample_idx)
                            counts = layer_data.multiplicities.index_select(0, sample_idx)
                            linear = row_z * int(self.ctx.nt) + batches.to(dtype=torch.long)
                            eligible_totals = torch.zeros(
                                (self.ctx.hidden_states * self.ctx.nt,),
                                dtype=torch.long,
                                device=device,
                            )
                            eligible_totals.scatter_add_(0, linear, counts)
                            eligible_totals = eligible_totals.reshape(
                                self.ctx.hidden_states,
                                self.ctx.nt,
                            )

                if eligible_totals is not None:
                    probabilities = torch.exp(torch.clamp(
                        log_rho - log_p64[active_pos],
                        max=0.0,
                    )).unsqueeze(1).expand_as(eligible_totals)
                    kept_by_block += _thin_multiplicities(
                        eligible_totals.reshape(-1),
                        probabilities.reshape(-1),
                        max_count_bound=layer_data.num_occurrences,
                    ).reshape(self.ctx.hidden_states, self.ctx.nt)

            if bool(productive_hidden.any().item()):
                prev_words[productive_hidden, active_word] |= 1 << active_bit
                has_previous = True

        med_raw = (kept_by_block.to(dtype=torch.float64) / float(self.ctx.ns)).median(dim=1).values
        positive = (med_raw > 0.0) & torch.isfinite(log_rho)
        if bool(positive.any().item()):
            result[positive] = torch.log(med_raw[positive]) - log_rho[positive]
        return result


__all__ = [
    "ActivePrefixEstimator", "CounterWorkloadStats",
    "HMMWeightedNFATensorCounter", "WeightedCountingContext",
]
