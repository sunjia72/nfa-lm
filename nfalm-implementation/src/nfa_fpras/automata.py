from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from operator import index
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple


State = Any
Node = Tuple[int, State]
_PAD_STATE, _SINK_STATE = "__PAD__", "__SINK__"
WILDCARD, PADDING = -1, -3


@dataclass
class NFA:
    states: List[State]
    initials: List[State]
    finals: List[State]
    t: int
    order: Optional[List[State]] = None

    def __post_init__(self) -> None:
        if self.t < 0:
            raise ValueError("t must be non-negative")
        self.alphabet = list(range(self.t + 1))
        order = self.order if self.order is not None else list(self.states)
        self._rank = {s: i for i, s in enumerate(order)}
        self.any_trans: Dict[State, Set[State]] = {s: set() for s in self.states}
        self.trans: Dict[State, Dict[int, Set[State]]] = {
            s: defaultdict(set) for s in self.states
        }

    def add_transition(self, src: State, sym: int, dst: State) -> None:
        if sym == WILDCARD:
            self.any_trans[src].add(dst)
        elif sym in self.alphabet:
            self.trans[src][sym].add(dst)
        else:
            raise ValueError(
                f"Invalid symbol {sym}. Must be {WILDCARD} (any) or in [0,{self.t}]"
            )

    @property
    def m(self) -> int:
        return len(self.states)

    def rank(self, s: State) -> int:
        return self._rank[s]


@dataclass
class UnrolledNFA:
    layers: List[List[Node]]
    pred: Dict[Node, Dict[int, List[Node]]]
    succ: Dict[Node, Dict[int, List[Node]]]
    initials: List[Node]
    finals: List[Node]
    col_index: List[Dict[Node, int]]
    alphabet: List[int]


def make_nfa(
    m: int,
    initials: Sequence[int],
    finals: Sequence[int],
    t: int,
    transitions: Iterable[Tuple[int, int, int]],
) -> NFA:
    nfa = NFA(states=list(range(m)), initials=list(initials), finals=list(finals), t=t)
    for u, a, v in transitions:
        nfa.add_transition(u, a, v)
    return nfa


def nfa_to_dict(nfa: NFA) -> Dict[str, object]:
    try:
        states = list(map(index, nfa.states))
        initials = sorted(set(map(index, nfa.initials)))
        finals = sorted(set(map(index, nfa.finals)))
    except TypeError as exc:
        raise TypeError("NFA serialization requires integer states") from exc
    if states != list(range(len(states))):
        raise ValueError("NFA states must be compact and ordered as 0..m-1")
    explicit = sorted({
        (src, int(symbol), index(dst))
        for src in states
        for symbol, destinations in nfa.trans[src].items()
        for dst in destinations
    })
    wildcard = sorted({
        (src, index(dst))
        for src in states
        for dst in nfa.any_trans.get(src, ())
    })
    known = set(states)
    referenced = {*initials, *finals}
    referenced.update(state for src, _, dst in explicit for state in (src, dst))
    referenced.update(state for src, dst in wildcard for state in (src, dst))
    if not referenced <= known:
        raise ValueError("NFA payload references a state outside the NFA")
    return {
        "alphabet_size": int(nfa.t) + 1,
        "states": states,
        "initials": initials,
        "finals": finals,
        "transitions": [list(edge) for edge in explicit],
        "wildcard_transitions": [list(edge) for edge in wildcard],
    }


def nfa_from_dict(payload: Mapping[str, object]) -> NFA:
    required = (
        "alphabet_size",
        "states",
        "initials",
        "finals",
        "transitions",
        "wildcard_transitions",
    )
    missing = [field for field in required if field not in payload]
    if missing:
        raise ValueError(f"NFA payload is missing {', '.join(missing)}")
    try:
        alphabet_size = index(payload["alphabet_size"])
        states = list(map(index, payload["states"]))
        initials = list(map(index, payload["initials"]))
        finals = list(map(index, payload["finals"]))
        explicit = [
            tuple(map(index, edge))
            for edge in payload["transitions"]
        ]
        wildcard = [
            tuple(map(index, edge))
            for edge in payload["wildcard_transitions"]
        ]
    except TypeError as exc:
        raise TypeError("NFA payload fields must contain integers") from exc
    if alphabet_size < 1:
        raise ValueError("alphabet_size must be positive")
    if states != list(range(len(states))):
        raise ValueError("states must be compact and ordered as 0..m-1")
    if any(len(edge) != 3 for edge in explicit):
        raise TypeError("each explicit transition must contain three integers")
    if any(len(edge) != 2 for edge in wildcard):
        raise TypeError("each wildcard transition must contain two integers")
    known = set(states)
    if not set(initials + finals) <= known:
        raise ValueError("initials and finals must be subsets of states")
    transitions = [tuple(edge) for edge in explicit]
    for src, symbol, dst in transitions:
        if src not in known or dst not in known:
            raise ValueError("transition references an unknown state")
        if not 0 <= symbol < alphabet_size:
            raise ValueError("transition has symbol outside the alphabet")
    for src, dst in wildcard:
        if src not in known or dst not in known:
            raise ValueError("wildcard transition references an unknown state")
        transitions.append((src, WILDCARD, dst))
    return make_nfa(
        len(states),
        initials,
        finals,
        alphabet_size - 1,
        transitions,
    )


def merge_equivalent_nfa_states(nfa: NFA) -> NFA:
    states = list(nfa.states)
    if not states:
        return nfa

    finals = set(nfa.finals)
    block: Dict[State, int] = {state: int(state in finals) for state in states}
    while True:
        sig_to_block: Dict[
            Tuple[int, bool, Tuple[Tuple[int, Tuple[int, ...]], ...], Tuple[int, ...]],
            int,
        ] = {}
        next_block: Dict[State, int] = {}
        for state in states:
            trans_sig = tuple(
                (
                    int(sym),
                    tuple(sorted({block[dst] for dst in nfa.trans[state].get(sym, set())})),
                )
                for sym in nfa.alphabet
            )
            any_sig = tuple(sorted({block[dst] for dst in nfa.any_trans.get(state, set())}))
            sig = (block[state], state in finals, trans_sig, any_sig)
            next_block[state] = sig_to_block.setdefault(sig, len(sig_to_block))
        if len(sig_to_block) == len(set(block.values())):
            block = next_block
            break
        block = next_block

    block_to_state: Dict[int, int] = {}
    for state in states:
        old_block = block[state]
        if old_block not in block_to_state:
            block_to_state[old_block] = len(block_to_state)
    state_map = {state: block_to_state[block[state]] for state in states}

    initials: List[int] = []
    seen_initials: Set[int] = set()
    for state in nfa.initials:
        mapped = state_map[state]
        if mapped not in seen_initials:
            initials.append(mapped)
            seen_initials.add(mapped)

    finals_out = sorted({state_map[state] for state in nfa.finals})
    transitions: Set[Tuple[int, int, int]] = set()
    for src in states:
        src_out = state_map[src]
        for sym, dsts in nfa.trans[src].items():
            for dst in dsts:
                transitions.add((src_out, int(sym), state_map[dst]))
        for dst in nfa.any_trans.get(src, set()):
            transitions.add((src_out, WILDCARD, state_map[dst]))

    return make_nfa(
        m=len(block_to_state),
        initials=initials,
        finals=finals_out,
        t=nfa.t,
        transitions=sorted(transitions),
    )


def unroll_nfa(nfa: NFA, n: int, n_low: Optional[int] = None) -> UnrolledNFA:
    if n_low is None:
        n_low = n
    if n_low > n:
        raise ValueError("n_low cannot exceed n")
    if len(nfa.initials) != 1:
        raise ValueError("unroll_nfa expects exactly one initial state")

    alphabet = list(nfa.alphabet)
    if n_low < n:
        alphabet.append(PADDING)

    initial_layer = 0
    terminal_layer = n
    layers_states: List[Set[State]] = [set() for _ in range(terminal_layer + 1)]
    initial_state = nfa.initials[0]
    layers_states[initial_layer].add(initial_state)

    pred: Dict[Node, Dict[int, List[Node]]] = {}
    succ: Dict[Node, Dict[int, List[Node]]] = {}

    def ensure(node: Node) -> None:
        if node not in pred:
            pred[node] = {a: [] for a in alphabet}
        if node not in succ:
            succ[node] = {a: [] for a in alphabet}

    initial_node = (initial_layer, initial_state)
    if n == 0 and n_low == 0 and initial_state in nfa.finals:
        terminal_node = initial_node
    else:
        terminal_node = (terminal_layer, _SINK_STATE)
        layers_states[terminal_layer].add(_SINK_STATE)

    ensure(initial_node)
    ensure(terminal_node)

    def add_edge(src: Node, sym: int, dst_state: State, dst_layer: int) -> None:
        if dst_layer == terminal_layer and (
            dst_state == _PAD_STATE or dst_state in nfa.finals
        ):
            dst = terminal_node
            layers_states[terminal_layer].add(terminal_node[1])
        else:
            layers_states[dst_layer].add(dst_state)
            dst = (dst_layer, dst_state)
        ensure(src)
        ensure(dst)
        succ[src][sym].append(dst)
        pred[dst][sym].append(src)

    for i in range(n):
        layer_i = i
        next_layer = layer_i + 1
        for s in list(layers_states[layer_i]):
            src = (layer_i, s)
            ensure(src)
            if s == _PAD_STATE:
                add_edge(src, PADDING, _PAD_STATE, next_layer)
                continue

            for a in nfa.alphabet:
                next_states = set(nfa.trans[s].get(a, set()))
                next_states.update(nfa.any_trans.get(s, set()))
                for t in next_states:
                    add_edge(src, a, t, next_layer)

            if n_low < n and i >= n_low and s in nfa.finals:
                add_edge(src, PADDING, _PAD_STATE, next_layer)

    live_nodes: Set[Node] = set()
    stack: List[Node] = [terminal_node]
    while stack:
        node = stack.pop()
        if node in live_nodes:
            continue
        live_nodes.add(node)
        for parents in pred.get(node, {}).values():
            for parent in parents:
                if parent not in live_nodes:
                    stack.append(parent)

    if initial_node not in live_nodes:
        live_nodes.add(initial_node)

    for i in range(terminal_layer + 1):
        layers_states[i] = {
            state
            for state in layers_states[i]
            if (i, state) in live_nodes
        }

    for node in list(pred):
        if node not in live_nodes:
            del pred[node]
            continue
        for sym in alphabet:
            pred[node][sym] = [parent for parent in pred[node][sym] if parent in live_nodes]
    for node in list(succ):
        if node not in live_nodes:
            del succ[node]
            continue
        for sym in alphabet:
            succ[node][sym] = [child for child in succ[node][sym] if child in live_nodes]

    def key_rank(st: State) -> int:
        if st == _SINK_STATE:
            return -2
        if st == _PAD_STATE:
            return -1
        return nfa.rank(st)

    layers: List[List[Node]] = []
    for i in range(terminal_layer + 1):
        layer = [(i, s) for s in layers_states[i]]
        layer.sort(key=lambda node: key_rank(node[1]))
        layers.append(layer)

    for i in range(terminal_layer + 1):
        for node in layers[i]:
            ensure(node)
            for a in alphabet:
                if i > 0:
                    arr = sorted(pred[node][a], key=lambda nd: key_rank(nd[1]))
                    dedup, seen = [], set()
                    for x in arr:
                        if x not in seen:
                            seen.add(x)
                            dedup.append(x)
                    pred[node][a] = dedup
                if i < terminal_layer:
                    arr = sorted(succ[node][a], key=lambda nd: key_rank(nd[1]))
                    dedup, seen = [], set()
                    for x in arr:
                        if x not in seen:
                            seen.add(x)
                            dedup.append(x)
                    succ[node][a] = dedup

    q_initial = [initial_node]
    q_final = [terminal_node]
    col_index = [
        {node: j for j, node in enumerate(layers[i])}
        for i in range(terminal_layer + 1)
    ]
    return UnrolledNFA(
        layers=layers,
        pred=pred,
        succ=succ,
        initials=q_initial,
        finals=q_final,
        col_index=col_index,
        alphabet=alphabet,
    )
CONTENT_LABEL = "__content__"
STOP_LABEL = "__stop__"


@dataclass(frozen=True)
class Regex:
    pass


@dataclass(frozen=True)
class EmptyRegex(Regex):
    pass


@dataclass(frozen=True)
class EpsilonRegex(Regex):
    pass


@dataclass(frozen=True)
class LabelSetRegex(Regex):
    labels: Tuple[str, ...]


@dataclass(frozen=True)
class ConcatRegex(Regex):
    parts: Tuple[Regex, ...]


@dataclass(frozen=True)
class UnionRegex(Regex):
    options: Tuple[Regex, ...]


@dataclass(frozen=True)
class StarRegex(Regex):
    child: Regex


@dataclass
class _GlushkovInfo:
    nullable: bool
    first: Set[int]
    last: Set[int]


def empty() -> Regex:
    return EmptyRegex()


def epsilon() -> Regex:
    return EpsilonRegex()


def label(name: str) -> Regex:
    return label_set([name])


def label_set(names: Iterable[str]) -> Regex:
    labels = tuple(dict.fromkeys(str(name) for name in names))
    if not labels:
        return empty()
    return LabelSetRegex(labels=labels)


def content() -> Regex:
    return label(CONTENT_LABEL)


def stop() -> Regex:
    return label(STOP_LABEL)


def token_label(name: str) -> Regex:
    return label(name)


def concat(*parts: Regex) -> Regex:
    flat: List[Regex] = []
    for part in parts:
        if isinstance(part, EmptyRegex):
            return empty()
        if isinstance(part, EpsilonRegex):
            continue
        if isinstance(part, ConcatRegex):
            flat.extend(part.parts)
        else:
            flat.append(part)
    if not flat:
        return epsilon()
    if len(flat) == 1:
        return flat[0]
    return ConcatRegex(parts=tuple(flat))


def union(*options: Regex) -> Regex:
    flat: List[Regex] = []
    for option in options:
        if isinstance(option, EmptyRegex):
            continue
        if isinstance(option, UnionRegex):
            flat.extend(option.options)
        else:
            flat.append(option)
    if not flat:
        return empty()
    if len(flat) == 1:
        return flat[0]
    return UnionRegex(options=tuple(flat))


def star(child: Regex) -> Regex:
    if isinstance(child, (EmptyRegex, EpsilonRegex)):
        return epsilon()
    if isinstance(child, StarRegex):
        return child
    return StarRegex(child=child)


def repeat_exact(child: Regex, count: int) -> Regex:
    if count < 0:
        raise ValueError("repeat count must be non-negative")
    if count == 0:
        return epsilon()
    return concat(*(child for _ in range(int(count))))


def repeat_range(child: Regex, low: int, high: int) -> Regex:
    if low < 0 or high < low:
        raise ValueError("repeat range must satisfy 0 <= low <= high")
    return union(*(repeat_exact(child, count) for count in range(int(low), int(high) + 1)))


def one_or_more(child: Regex) -> Regex:
    return concat(child, star(child))


def optional(child: Regex) -> Regex:
    return union(epsilon(), child)


class RegexSyntaxError(ValueError):
    pass


class _RegexParser:
    def __init__(self, text: str):
        self.text = text
        self.pos = 0

    def parse(self) -> Regex:
        out = self._parse_union()
        self._skip_ws()
        if not self._eof():
            raise self._error(f"unexpected character {self._peek()!r}")
        return out

    def _parse_union(self) -> Regex:
        options = [self._parse_concat()]
        while True:
            self._skip_ws()
            if not self._consume("|"):
                break
            options.append(self._parse_concat())
        return union(*options)

    def _parse_concat(self) -> Regex:
        parts: List[Regex] = []
        while True:
            self._skip_ws()
            if self._eof() or self._peek() in ")|":
                break
            parts.append(self._parse_repeat())
        return concat(*parts)

    def _parse_repeat(self) -> Regex:
        out = self._parse_atom()
        while True:
            self._skip_ws()
            if self._consume("*"):
                out = star(out)
            elif self._consume("+"):
                out = one_or_more(out)
            elif self._consume("?"):
                out = optional(out)
            elif self._consume("{"):
                out = self._parse_braced_repeat(out)
            else:
                break
        return out

    def _parse_atom(self) -> Regex:
        self._skip_ws()
        if self._consume("("):
            out = self._parse_union()
            self._skip_ws()
            if not self._consume(")"):
                raise self._error("expected ')'")
            return out
        if self._consume("."):
            return content()
        if self._consume("$"):
            return stop()
        label_name = self._parse_label()
        if label_name is None:
            raise self._error("expected token-class label, '.', '$', or '('")
        return token_label(label_name)

    def _parse_braced_repeat(self, child: Regex) -> Regex:
        self._skip_ws()
        low = self._parse_uint()
        self._skip_ws()
        if self._consume("}"):
            if low is None:
                raise self._error("expected repeat count before '}'")
            return repeat_exact(child, low)
        if not self._consume(","):
            raise self._error("expected ',' or '}' in repeat bound")
        self._skip_ws()
        high = self._parse_uint()
        self._skip_ws()
        if not self._consume("}"):
            raise self._error("expected '}'")
        if low is None and high is None:
            raise self._error("repeat bound cannot be empty")
        if low is None:
            return repeat_range(child, 0, int(high))
        if high is None:
            return concat(repeat_exact(child, int(low)), star(child))
        return repeat_range(child, int(low), int(high))

    def _parse_label(self) -> Optional[str]:
        self._skip_ws()
        if self._eof():
            return None
        ch = self._peek()
        if ch in "()|*+?{},.$":
            return None
        if ch in {"'", '"'}:
            return self._parse_quoted_label(ch)
        start = self.pos
        while not self._eof():
            ch = self._peek()
            if ch.isspace() or ch in "()|*+?{},.$":
                break
            self.pos += 1
        return self.text[start:self.pos] if self.pos > start else None

    def _parse_quoted_label(self, quote: str) -> str:
        self.pos += 1
        chars: List[str] = []
        while not self._eof():
            ch = self._peek()
            self.pos += 1
            if ch == quote:
                if not chars:
                    raise self._error("quoted label cannot be empty")
                return "".join(chars)
            if ch == "\\":
                if self._eof():
                    raise self._error("unterminated escape in quoted label")
                chars.append(self._peek())
                self.pos += 1
            else:
                chars.append(ch)
        raise self._error("unterminated quoted label")

    def _parse_uint(self) -> Optional[int]:
        self._skip_ws()
        start = self.pos
        while not self._eof() and self._peek().isdigit():
            self.pos += 1
        if self.pos == start:
            return None
        return int(self.text[start:self.pos])

    def _skip_ws(self) -> None:
        while not self._eof() and self._peek().isspace():
            self.pos += 1

    def _peek(self) -> str:
        return self.text[self.pos]

    def _consume(self, token: str) -> bool:
        if self.text.startswith(token, self.pos):
            self.pos += len(token)
            return True
        return False

    def _eof(self) -> bool:
        return self.pos >= len(self.text)

    def _error(self, message: str) -> RegexSyntaxError:
        return RegexSyntaxError(f"{message} at offset {self.pos} in {self.text!r}")


def parse_regex(text: str) -> Regex:
    return _RegexParser(str(text)).parse()


def require_terminal_stop(regex: Regex) -> None:
    def is_stop_leaf(node: Regex) -> bool:
        return isinstance(node, LabelSetRegex) and node.labels == (STOP_LABEL,)

    def contains_stop(node: Regex) -> bool:
        if isinstance(node, LabelSetRegex):
            return STOP_LABEL in node.labels
        if isinstance(node, ConcatRegex):
            return any(contains_stop(part) for part in node.parts)
        if isinstance(node, UnionRegex):
            return any(contains_stop(option) for option in node.options)
        if isinstance(node, StarRegex):
            return contains_stop(node.child)
        return False

    if is_stop_leaf(regex):
        return
    if isinstance(regex, ConcatRegex) and is_stop_leaf(regex.parts[-1]):
        if not any(contains_stop(part) for part in regex.parts[:-1]):
            return
    raise ValueError(
        "generation regex must contain exactly one terminal '$' (STOP); "
        "write the constraint as '<content expression> $'"
    )


def _glushkov_analyze(
    regex: Regex,
    *,
    label_to_symbols: Mapping[str, Iterable[int]],
    next_pos: List[int],
    position_symbols: Dict[int, Tuple[int, ...]],
    follow: Dict[int, Set[int]],
) -> _GlushkovInfo:
    if isinstance(regex, EmptyRegex):
        return _GlushkovInfo(nullable=False, first=set(), last=set())
    if isinstance(regex, EpsilonRegex):
        return _GlushkovInfo(nullable=True, first=set(), last=set())
    if isinstance(regex, LabelSetRegex):
        symbols: List[int] = []
        for label_name in regex.labels:
            if label_name not in label_to_symbols:
                raise ValueError(f"regex label {label_name!r} has no token-class binding")
            for sym in label_to_symbols[label_name]:
                isym = int(sym)
                if isym not in symbols:
                    symbols.append(isym)
        if not symbols:
            return _GlushkovInfo(nullable=False, first=set(), last=set())
        pos = next_pos[0]
        next_pos[0] += 1
        position_symbols[pos] = tuple(symbols)
        follow.setdefault(pos, set())
        return _GlushkovInfo(nullable=False, first={pos}, last={pos})
    if isinstance(regex, UnionRegex):
        nullable = False
        first: Set[int] = set()
        last: Set[int] = set()
        for option in regex.options:
            info = _glushkov_analyze(
                option,
                label_to_symbols=label_to_symbols,
                next_pos=next_pos,
                position_symbols=position_symbols,
                follow=follow,
            )
            nullable = nullable or info.nullable
            first.update(info.first)
            last.update(info.last)
        return _GlushkovInfo(nullable=nullable, first=first, last=last)
    if isinstance(regex, ConcatRegex):
        info = _GlushkovInfo(nullable=True, first=set(), last=set())
        for part in regex.parts:
            rhs = _glushkov_analyze(
                part,
                label_to_symbols=label_to_symbols,
                next_pos=next_pos,
                position_symbols=position_symbols,
                follow=follow,
            )
            for left_pos in info.last:
                follow.setdefault(left_pos, set()).update(rhs.first)
            first = set(info.first)
            if info.nullable:
                first.update(rhs.first)
            last = set(rhs.last)
            if rhs.nullable:
                last.update(info.last)
            info = _GlushkovInfo(
                nullable=info.nullable and rhs.nullable,
                first=first,
                last=last,
            )
        return info
    if isinstance(regex, StarRegex):
        child = _glushkov_analyze(
            regex.child,
            label_to_symbols=label_to_symbols,
            next_pos=next_pos,
            position_symbols=position_symbols,
            follow=follow,
        )
        for left_pos in child.last:
            follow.setdefault(left_pos, set()).update(child.first)
        return _GlushkovInfo(nullable=True, first=set(child.first), last=set(child.last))
    raise TypeError(f"unsupported regex node: {type(regex).__name__}")


def glushkov_nfa(
    regex: Regex,
    *,
    label_to_symbols: Mapping[str, Iterable[int]],
    alphabet_size: Optional[int] = None,
    compact: bool = True,
) -> NFA:
    next_pos = [1]
    position_symbols: Dict[int, Tuple[int, ...]] = {}
    follow: Dict[int, Set[int]] = {}
    info = _glushkov_analyze(
        regex,
        label_to_symbols=label_to_symbols,
        next_pos=next_pos,
        position_symbols=position_symbols,
        follow=follow,
    )
    position_count = next_pos[0] - 1
    transitions: List[Tuple[int, int, int]] = []
    max_symbol = -1

    def add_label_edges(src: int, dst: int) -> None:
        nonlocal max_symbol
        for sym in position_symbols[dst]:
            transitions.append((src, int(sym), dst))
            max_symbol = max(max_symbol, int(sym))

    for dst in sorted(info.first):
        add_label_edges(0, dst)
    for src, dsts in follow.items():
        for dst in sorted(dsts):
            add_label_edges(src, dst)

    finals = sorted(info.last)
    if info.nullable:
        finals = [0, *finals]
    if alphabet_size is not None:
        max_symbol = max(max_symbol, int(alphabet_size) - 1)
    if max_symbol < 0:
        max_symbol = 0
    nfa = make_nfa(
        m=position_count + 1,
        initials=[0],
        finals=finals,
        t=max_symbol,
        transitions=transitions,
    )
    return merge_equivalent_nfa_states(nfa) if compact else nfa


__all__ = [
    "CONTENT_LABEL", "STOP_LABEL", "ConcatRegex", "EmptyRegex",
    "EpsilonRegex", "LabelSetRegex", "NFA", "PADDING", "Regex",
    "RegexSyntaxError", "StarRegex", "UnionRegex", "UnrolledNFA",
    "WILDCARD", "concat", "content", "empty", "epsilon", "glushkov_nfa",
    "label", "label_set", "make_nfa", "merge_equivalent_nfa_states",
    "nfa_from_dict", "nfa_to_dict", "one_or_more", "optional", "parse_regex",
    "repeat_exact", "repeat_range", "require_terminal_stop", "star", "stop",
    "token_label", "union", "unroll_nfa",
]
