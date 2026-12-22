from __future__ import annotations

from importlib import import_module
__version__ = "0.1.0"

_MODULE_EXPORTS = {
    ".automata": (
        "NFA", "PADDING", "Regex", "UnrolledNFA", "WILDCARD", "glushkov_nfa",
        "make_nfa", "merge_equivalent_nfa_states", "nfa_from_dict",
        "nfa_to_dict", "parse_regex", "require_terminal_stop", "unroll_nfa",
    ),
    ".fpras": (
        "ActivePrefixEstimator", "CounterWorkloadStats",
        "HMMWeightedNFATensorCounter", "WeightedCountingContext",
    ),
    ".generation": (
        "ConstrainedGenerationArtifacts", "ConstrainedGenerator",
        "PreparationConfig",
        "prepare_nfa_constraint_artifacts",
        "prepare_regex_constraint_artifacts",
        "valid_generation_token_mask",
    ),
    ".hmm": ("HMM",),
}

_EXPORT_MODULE = {
    name: module_name
    for module_name, names in _MODULE_EXPORTS.items()
    for name in names
}
__all__ = sorted(_EXPORT_MODULE)


def __getattr__(name: str) -> object:
    try:
        module_name = _EXPORT_MODULE[name]
    except KeyError as exc:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}") from exc
    value = getattr(import_module(module_name, __name__), name)
    globals()[name] = value
    return value
