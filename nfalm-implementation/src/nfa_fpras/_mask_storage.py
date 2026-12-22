from __future__ import annotations

from typing import Iterable, Optional, Tuple

import torch


__all__: list[str] = []


MASK_WORD_BITS = torch.iinfo(torch.int64).bits - 1
MASK_WORD_MAX = (1 << MASK_WORD_BITS) - 1


class LayerMaskLayout:
    def __init__(self, width: int, word_bits: int = MASK_WORD_BITS) -> None:
        self.width = int(width)
        self.word_bits = int(word_bits)
        if self.width < 0:
            raise ValueError("mask width must be non-negative")
        if not (1 <= self.word_bits < torch.iinfo(torch.int64).bits):
            raise ValueError("mask word payload must fit in a signed int64")

    @property
    def num_words(self) -> int:
        return max(1, (self.width + self.word_bits - 1) // self.word_bits)

    @property
    def final_word_mask(self) -> int:
        if self.width == 0:
            return 0
        used = self.width % self.word_bits
        return (1 << used) - 1 if used else (1 << self.word_bits) - 1

    def bit_location(self, column: int) -> Tuple[int, int]:
        column = int(column)
        if not 0 <= column < self.width:
            raise IndexError(f"mask column {column} is outside width {self.width}")
        return divmod(column, self.word_bits)


def _empty_mask_words(
    device: str | torch.device,
    num_words: int,
) -> torch.Tensor:
    return torch.empty(
        (0, int(num_words)),
        dtype=torch.long,
        device=torch.device(device),
    )


def _as_mask_words(
    masks: torch.Tensor,
    layout: LayerMaskLayout,
) -> torch.Tensor:
    if masks.ndim == 1:
        if layout.num_words != 1:
            if masks.numel() == 0:
                return _empty_mask_words(masks.device, layout.num_words)
            raise ValueError(
                f"one-dimensional cache cannot represent {layout.width} states"
            )
        return masks.to(dtype=torch.long).reshape(-1, 1)
    if masks.ndim != 2 or int(masks.shape[1]) != layout.num_words:
        raise ValueError(
            "cache mask shape does not match layer layout: "
            f"shape={tuple(masks.shape)} words={layout.num_words}"
        )
    return masks.to(dtype=torch.long)


def _mask_words_from_indices(
    indices: Iterable[int],
    layout: LayerMaskLayout,
    *,
    device: str | torch.device,
) -> torch.Tensor:
    words = torch.zeros(
        (layout.num_words,),
        dtype=torch.long,
        device=torch.device(device),
    )
    values = [0 for _ in range(layout.num_words)]
    for column in indices:
        word, bit = layout.bit_location(int(column))
        values[word] |= 1 << bit
    if values:
        words.copy_(torch.tensor(values, dtype=torch.long, device=words.device))
    return words


class TensorWeightedLayerData:
    def __init__(
        self,
        *,
        productive: torch.Tensor,
        log_p: torch.Tensor,
        log_w_hat: torch.Tensor,
        starts: torch.Tensor,
        ends: torch.Tensor,
        batch_ids: torch.Tensor,
        multiplicities: torch.Tensor,
        block_totals: torch.Tensor,
        cache_rows: Optional[torch.Tensor] = None,
        cache_mask_values: Optional[torch.Tensor] = None,
        cache_mask_ids: Optional[torch.Tensor] = None,
        num_occurrences: int = 0,
        mask_width: int = 0,
    ) -> None:
        self.productive = productive
        self.log_p = log_p
        self.log_w_hat = log_w_hat
        self.starts = starts
        self.ends = ends
        self.batch_ids = batch_ids
        self.multiplicities = multiplicities
        self.block_totals = block_totals
        self.num_occurrences = int(num_occurrences)
        self.mask_width = int(mask_width or productive.shape[0])
        self._dense_cache_rows: Optional[torch.Tensor] = None
        self.cache_mask_values: Optional[torch.Tensor] = None
        self.cache_mask_ids: Optional[torch.Tensor] = None
        if cache_mask_values is not None or cache_mask_ids is not None:
            if cache_mask_values is None or cache_mask_ids is None:
                raise ValueError("mask values and IDs must be provided together")
            self.set_indexed_cache(cache_mask_values, cache_mask_ids)
        else:
            if cache_rows is None:
                layout = LayerMaskLayout(self.mask_width)
                cache_rows = _empty_mask_words(productive.device, layout.num_words)
            self.set_dense_cache(cache_rows)

    @property
    def is_mask_indexed(self) -> bool:
        return self.cache_mask_values is not None

    @property
    def num_cache_rows(self) -> int:
        if self.is_mask_indexed:
            assert self.cache_mask_ids is not None
            return int(self.cache_mask_ids.numel())
        assert self._dense_cache_rows is not None
        return int(self._dense_cache_rows.shape[0])

    @property
    def cache_rows(self) -> torch.Tensor:
        return self.gather_cache_rows()

    @cache_rows.setter
    def cache_rows(self, rows: torch.Tensor) -> None:
        self.set_dense_cache(rows)

    def set_dense_cache(self, rows: torch.Tensor) -> None:
        layout = LayerMaskLayout(self.mask_width)
        self._dense_cache_rows = _as_mask_words(rows, layout)
        self.cache_mask_values = None
        self.cache_mask_ids = None

    def set_indexed_cache(
        self,
        values: torch.Tensor,
        ids: torch.Tensor,
    ) -> None:
        layout = LayerMaskLayout(self.mask_width)
        values = _as_mask_words(values, layout)
        ids = ids.to(device=values.device, dtype=torch.long).reshape(-1)
        if values.shape[0] == 0 and ids.numel() != 0:
            raise ValueError("nonempty mask IDs require a nonempty dictionary")
        self._dense_cache_rows = None
        self.cache_mask_values = values
        self.cache_mask_ids = ids

    def projection_source(self) -> Tuple[torch.Tensor, Optional[torch.Tensor], bool]:
        if self.is_mask_indexed:
            assert self.cache_mask_values is not None
            assert self.cache_mask_ids is not None
            return self.cache_mask_values, self.cache_mask_ids, True
        assert self._dense_cache_rows is not None
        return self._dense_cache_rows, None, False

    def gather_cache_rows(
        self,
        row_indices: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        if not self.is_mask_indexed:
            assert self._dense_cache_rows is not None
            if row_indices is None:
                return self._dense_cache_rows
            return self._dense_cache_rows.index_select(0, row_indices.to(dtype=torch.long))
        assert self.cache_mask_values is not None
        assert self.cache_mask_ids is not None
        ids = self.cache_mask_ids
        if row_indices is not None:
            ids = ids.index_select(0, row_indices.to(dtype=torch.long))
        return self.cache_mask_values.index_select(0, ids)

    def to_device(
        self,
        device: str | torch.device,
        *,
        non_blocking: bool = False,
    ) -> "TensorWeightedLayerData":
        target = torch.device(device)
        if self.log_p.device == target:
            return self
        common = dict(
            productive=self.productive.to(device=target, non_blocking=non_blocking),
            log_p=self.log_p.to(device=target, non_blocking=non_blocking),
            log_w_hat=self.log_w_hat.to(device=target, non_blocking=non_blocking),
            starts=self.starts.to(device=target, non_blocking=non_blocking),
            ends=self.ends.to(device=target, non_blocking=non_blocking),
            batch_ids=self.batch_ids.to(device=target, non_blocking=non_blocking),
            multiplicities=self.multiplicities.to(device=target, non_blocking=non_blocking),
            block_totals=self.block_totals.to(device=target, non_blocking=non_blocking),
            num_occurrences=self.num_occurrences,
            mask_width=self.mask_width,
        )
        if self.is_mask_indexed:
            assert self.cache_mask_values is not None
            assert self.cache_mask_ids is not None
            return TensorWeightedLayerData(
                **common,
                cache_mask_values=self.cache_mask_values.to(
                    device=target, non_blocking=non_blocking
                ),
                cache_mask_ids=self.cache_mask_ids.to(
                    device=target, non_blocking=non_blocking
                ),
            )
        assert self._dense_cache_rows is not None
        return TensorWeightedLayerData(
            **common,
            cache_rows=self._dense_cache_rows.to(
                device=target, non_blocking=non_blocking
            ),
        )

def _coalesce_buckets(
    segment_ids: torch.Tensor,
    batch_ids: torch.Tensor,
    cache_rows: torch.Tensor,
    multiplicities: torch.Tensor,
    *,
    num_segments: int,
    nt: int,
    cache_bits: int,
    assume_positive: bool = False,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    layout = LayerMaskLayout(int(cache_bits))
    cache_words = _as_mask_words(cache_rows, layout)
    if assume_positive:
        if multiplicities.numel() == 0:
            empty = torch.empty((0,), dtype=torch.long, device=segment_ids.device)
            return empty, empty, _empty_mask_words(segment_ids.device, layout.num_words), empty
        segment_ids = segment_ids.to(dtype=torch.long)
        batch_ids = batch_ids.to(dtype=torch.long)
        multiplicities = multiplicities.to(dtype=torch.long)
    else:
        positive = multiplicities > 0
        if not bool(positive.any().item()):
            empty = torch.empty((0,), dtype=torch.long, device=segment_ids.device)
            return empty, empty, _empty_mask_words(segment_ids.device, layout.num_words), empty
        segment_ids = segment_ids[positive].to(dtype=torch.long)
        batch_ids = batch_ids[positive].to(dtype=torch.long)
        cache_words = cache_words[positive]
        multiplicities = multiplicities[positive].to(dtype=torch.long)
    groups = segment_ids * int(nt) + batch_ids
    group_bits = max(1, max(0, int(num_segments) * int(nt) - 1).bit_length())
    if layout.num_words == 1 and int(cache_bits) + group_bits <= MASK_WORD_BITS:
        keys = (groups << int(cache_bits)) | cache_words[:, 0]
        unique, inverse = torch.unique(keys, sorted=True, return_inverse=True)
        counts = torch.zeros((unique.numel(),), dtype=torch.long, device=keys.device)
        counts.scatter_add_(0, inverse, multiplicities)
        if cache_bits:
            out_cache = unique & ((1 << int(cache_bits)) - 1)
            out_groups = unique >> int(cache_bits)
        else:
            out_cache, out_groups = torch.zeros_like(unique), unique
        return (
            torch.div(out_groups, int(nt), rounding_mode="floor"),
            out_groups.remainder(int(nt)),
            out_cache.reshape(-1, 1),
            counts,
        )
    keys = torch.cat((groups.unsqueeze(1), cache_words), dim=1)
    unique, inverse = torch.unique(keys, dim=0, sorted=True, return_inverse=True)
    counts = torch.zeros((unique.shape[0],), dtype=torch.long, device=keys.device)
    counts.scatter_add_(0, inverse, multiplicities)
    out_groups, out_cache = unique[:, 0], unique[:, 1:]
    order = torch.argsort(out_groups, stable=True)
    out_groups = out_groups.index_select(0, order)
    return (
        torch.div(out_groups, int(nt), rounding_mode="floor"),
        out_groups.remainder(int(nt)),
        out_cache.index_select(0, order),
        counts.index_select(0, order),
    )


def _coalesce_bucket_mask_ids(
    segment_ids: torch.Tensor,
    batch_ids: torch.Tensor,
    mask_ids: torch.Tensor,
    multiplicities: torch.Tensor,
    *,
    num_segments: int,
    nt: int,
    num_masks: int,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    if multiplicities.numel() == 0:
        empty = torch.empty((0,), dtype=torch.long, device=segment_ids.device)
        return empty, empty, empty, empty
    groups = segment_ids.to(dtype=torch.long) * int(nt) + batch_ids.to(dtype=torch.long)
    mask_ids = mask_ids.to(dtype=torch.long)
    multiplicities = multiplicities.to(dtype=torch.long)
    key_width = max(1, int(num_masks))
    max_key = int(num_segments) * int(nt) * key_width - 1
    if max_key <= torch.iinfo(torch.int64).max:
        keys = groups * key_width + mask_ids
        unique, inverse = torch.unique(keys, sorted=True, return_inverse=True)
        counts = torch.zeros((unique.numel(),), dtype=torch.long, device=keys.device)
        counts.scatter_add_(0, inverse, multiplicities)
        out_groups = torch.div(unique, key_width, rounding_mode="floor")
        out_ids = unique.remainder(key_width)
    else:
        keys = torch.stack((groups, mask_ids), dim=1)
        unique, inverse = torch.unique(keys, dim=0, sorted=True, return_inverse=True)
        counts = torch.zeros((unique.shape[0],), dtype=torch.long, device=keys.device)
        counts.scatter_add_(0, inverse, multiplicities)
        out_groups, out_ids = unique[:, 0], unique[:, 1]
        order = torch.argsort(out_groups, stable=True)
        out_groups = out_groups.index_select(0, order)
        out_ids = out_ids.index_select(0, order)
        counts = counts.index_select(0, order)
    return (
        torch.div(out_groups, int(nt), rounding_mode="floor"),
        out_groups.remainder(int(nt)),
        out_ids,
        counts,
    )


def _compact_mask_ids(
    values: torch.Tensor,
    ids: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor]:
    ids = ids.to(dtype=torch.long).reshape(-1)
    if ids.numel() == 0:
        return values[:0], ids
    if values.shape[0] == 0:
        raise ValueError("nonempty mask IDs require a nonempty dictionary")
    if int(values.shape[0]) <= int(ids.numel()):
        occupied = torch.zeros(
            (values.shape[0],), dtype=torch.bool, device=values.device
        )
        occupied.index_fill_(0, ids, True)
        used = torch.nonzero(occupied, as_tuple=False).squeeze(1)
        if used.numel() == values.shape[0]:
            return values, ids
        old_to_new = torch.cumsum(occupied, dim=0, dtype=torch.long) - 1
        return values.index_select(0, used), old_to_new.index_select(0, ids)
    used, compact_ids = torch.unique(ids, sorted=True, return_inverse=True)
    return values.index_select(0, used), compact_ids
