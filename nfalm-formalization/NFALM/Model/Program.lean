import NFALM.Model.Prelude
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Option

/-!
# NFALM — the shared algorithm (Algorithms 1–4 of sections/4_method.tex)

This module transcribes the paper's algorithm as executable Lean:

* `precompute` — Algorithm `alg:hmm-weighted-count-nfa` together with its subroutine
  `estimateAndSample` (Algorithm `alg:weighted-estimate-sample`), including the
  unrolling, the main-paper parameter assignment, the `n_u` repetitions, the default and
  terminal initialisation, the backward layer order `n-1, …, 0` (layer `0` included),
  the `θ` budget test after every `estimateAndSample` call and the `fail^j` flags;
* `compute` — Algorithm `alg:hmm-weighted-prefix-estimate`;
* `generate` — the generation loop of Algorithm `alg:overview`, which calls the same
  `precompute` and `compute`;
* `prefixQueries` — the experiment of `thm:prefix-accuracy`: one `precompute`, then
  `compute` on every nonempty prefix `x_{1:ℓ}`, `ℓ = 1, …, n`, of a fixed word.

## Representation choices (and why)

* **Scalars.** Exact real arithmetic (comparisons, `min`, inverse, `log`) is not
  computable in Lean, so the program is polymorphic in an ordered field `K` with a
  `FloorSemiring` (for `⌈·⌉₊`) and takes the natural logarithm `log : K → K` as an
  argument. `Model/Run.lean` instantiates `K := ℝ` and `log := Real.log`; the theorem is
  about that instance only.
* **Randomness.** The program is written in an arbitrary monad `m` and draws all of its
  randomness through one explicit primitive, `Random.reduce S p`: *include each
  `s ∈ S` independently with probability `p s`* (sections/4_method.tex:208, with a
  per-element rate). `Model/Run.lean` supplies the law (`m := PMF`, independent
  Bernoulli inclusions). Keeping `m` abstract lets `Analysis/` also run the very same
  program on a coin tape to build the paper's couplings (`N^θ`, `N`, `N^*`).
* **Batching of `reduce` calls.** Inside one `r`, the paper calls
  `reduce((a,b')·S^{r,j}(qᵢ,b'), ρψ/p(qᵢ,b'))` once per productive edge
  (precompute) and `reduce(S^{r,j}(q,b), ρ_R/p(q,b))` once per `q ∈ R_b^+` (compute).
  Here each such family is issued as one `Random.reduce` call on the *edge-tagged*
  (resp. state-tagged) disjoint union, with the paper's per-edge (per-state) rate on
  each element. Because inclusion is independent per element, this has the same joint
  law as the separate calls; it is done because the edges are indexed by symbols of
  `Σ`, which carries no order, and a monadic loop needs an order. *Modelling note,
  not a gap:* the identity is immediate from the per-element semantics of `reduce`.
* **Sets.** Sample sets are `Finset (Atom Sym h)`, atoms being pairs
  `(x', y') : List Sym × List (Fin h)`. The canonical unions are `Finset` unions.
* **Unrolled automaton.** `UState Q` has copies `mid ℓ q` and the single terminal
  `final = q_F^n`. `layer A n ℓ` is `Q^ℓ` of `A^u` (forward-reachable copies only for
  `0 < ℓ < n`, `{q₀⁰}` at `ℓ = 0`, `{q_F^n}` at `ℓ = n`), so `cardQu` is `|Q^u|` as the
  parameters require (sections/3_canonical_runs.tex:4).
* **`first`.** Semantic: the least successor (resp. reached state) under the
  universally quantified order on `Q` whose suffix language contains the word. The
  membership cache of Appendix A is not used (it only matters for running time).
* **Median.** `median` is the lower median of the sorted list. It satisfies the
  paper's convention (≥ N/2 values ≤ m and ≥ N/2 values ≥ m, sections/99_appendix.tex:350-352);
  that is a proof obligation for `Analysis/`.
* **Rate update.** `p ← min(ρ, Ŵ⁻¹)` uses the paper's `0⁻¹ = +∞`
  (sections/2_preliminaries.tex:12): it is transcribed as `if Ŵ = 0 then ρ else min ρ Ŵ⁻¹`.
* **Precompute's return.** `PreState` returns, besides `Ŵ^j`, `p^j`, `S^{r,j}`, the
  flag `fail^j` that `compute` reads (the paper's Return line omits it).
* **Order of the loops.** Within a layer, `q` is visited in increasing order of `Q`;
  `b` in the order `λ` (layer 0) or `0, …, h-1`; `r` and `j` increasingly.

## Correspondence ledger

| paper (sections/4_method.tex unless stated) | Lean |
|---|---|
| `A^u`, `Q^ℓ`, `|Q^u|` (precompute.1, l.99; 3_canonical_runs.tex:4) | `UState`, `layerStates`, `layer`, `cardQu` |
| `T^u` | `succ` |
| `L(q, q_F^n)` | `accepts` |
| `first(q, a, x')`, `first(R, x)` | `firstSucc`, `firstIn` |
| `H_ℓ` | `labels` |
| `E_ℓ(q, b)` (3_canonical_runs.tex) | `edges` (with `productiveAux`) |
| `κ, n_t, n_u, n_s, θ` (precompute.2–3, l.101-107) | `params` (natural log; `⌈·⌉₊`) |
| `fail^j ← 0`, defaults `0, 1, ∅`, terminal `1, 1, {(λ,λ)}` (precompute.4–6) | `Rep.init`, `Node.default`, `Node.terminal` |
| backward order `ℓ = n-1..0`, `q ∈ Q^ℓ` (precompute.7) | `schedule` |
| budget test, `fail^j ← 1`, go to `j+1` (precompute.8) | `total`, `runRep` |
| Return (precompute.9) | `PreState`, `precompute` |
| `E_ℓ(q,b) = ∅ ⇒ continue` (eAS.1) | `updateNode` (else branch) |
| common rate `ρ` (eAS.2) | `updateNode` (`ρ`) |
| expand + reduce (eAS.3) | `updateNode` (`cand`, `Random.reduce`) |
| canonical union (eAS.4) | `updateNode` (filter by `firstSucc`) |
| block means, median (eAS.5–6) | `blockMeans`, `median` |
| rate update (eAS.7) | `updateNode` (`p`) |
| final reduce (eAS.8) | `updateNode` (`S`) |
| `estimateAndSample(q, j, ℓ)` over `b ∈ H_ℓ` | `estimateAndSample` |
| `reduce(S, p)` (l.208) | `Random.reduce` (law in `Model/Run.lean`) |
| compute.1 `R = R(x_{1:ℓ})` | `compute` (`R := A.evalFrom {q₀} x`, read at layer `ℓ`) |
| compute.2 `ℓ = n ⇒ 1_{q_F^n ∈ R}` | `compute` (first branch) |
| compute.3 `P_hmm(x_{1:ℓ}) = 0 ⇒ 0` | `compute` (second branch, `likelihood`) |
| compute.4 `fail^j ⇒ P̂^j = 0` | `estimateRep` (first branch) |
| compute.5–9 `R_b^+`, `ρ_R`, reduce, canonical union, block means, median | `estimateRep` |
| compute.10 posterior aggregation | `estimateRep` (`posterior`) |
| compute.11 outer median | `compute` |
| `P_hmm(y_ℓ = b | x_{1:ℓ})` | `posterior` (forward algorithm, `forward`, `likelihood`) |
| overview.1–7 (l.8-29), incl. fallback | `generate`, `completion`, `coReach` |
| theorem experiment (5_proof_sketch.tex:68-79) | `prefixQueries` |

## Subroutines and their contracts

* `Random.reduce` (l.208) — input a finite set and per-element rates; output a subset.
  Implementation: an explicit parameter of the program; its law is defined (not
  assumed) in `Model/Run.lean`. Correctness obligation (Analysis): every call site
  passes rates in `[0, 1]` (reduce legality: `ρψ/p(qᵢ,b') ≤ 1`, `p/ρ ≤ 1`,
  `ρ_R/p(q,b) ≤ 1`). No cost claim.
* `median` — lower median; obligation: paper's median property, median of a constant
  list, median-in-closed-interval under a strict majority.
* `forward`/`likelihood`/`posterior` — forward algorithm; obligation (Interface):
  `likelihood M x = M.prefixProb x` and `posterior` is the conditional law of `y_ℓ`.
* `accepts`, `firstSucc`, `firstIn`, `edges` — obligations (Interface): `accepts`
  decides `L(q, q_F^n)` for `q ∈ Q^u`; `edges` is the paper's recursive `E_ℓ(q,b)`;
  `E_ℓ(q,b) ≠ ∅ ↔ Z_+(q,b) ≠ ∅`.
* `generate` additionally takes a token sampler `draw` (sample proportional to the
  given nonnegative weights) and a language model `lm`; it needs an order on `Σ` for the
  paper's "fixed rule" fallback and to enumerate `Σ`. It is not observed by
  `thm:prefix-accuracy`; its law is left to the sibling theorem.

No cost currency is introduced: `thm:prefix-accuracy` is a correctness/probability
claim. Helper evaluation (`productiveAux`, `accepts`) is semantic and unmemoised.

The analysis-only processes `N^j`, `N^{*,j}` and the events `A^j, B^j, C^j, E_ℓ^j`
are deliberately absent.
-/

set_option autoImplicit false

namespace NFALM.Program

/-! ### Data -/

/-- States of the unrolled automaton `A^u`: the copy `q^ℓ` of an NFA state at layer `ℓ`,
or the single terminal state `q_F^n`. -/
inductive UState (Q : Type) where
  | mid (l : ℕ) (q : Q)
  | final
  deriving DecidableEq

/-- An atom `(x', y')`: a suffix word together with its hidden labels. -/
abbrev Atom (Sym : Type) (h : ℕ) := List Sym × List (Fin h)

/-- An edge `(a, qᵢ, b')` of the product graph. -/
abbrev Edge (Sym Q : Type) (h : ℕ) := Sym × UState Q × Fin h

/-- The single source of randomness: `reduce S p` returns a random subset of `S`
containing each `s ∈ S` independently with probability `p s`
(sections/4_method.tex:208; the paper's `reduce(S, p)` is the constant-rate case).
The law is fixed in `Model/Run.lean`. -/
structure Random (m : Type → Type) (K : Type) where
  /-- Independent per-element thinning. -/
  reduce : {α : Type} → [DecidableEq α] → Finset α → (α → K) → m (Finset α)

/-- The main-paper parameter block (sections/4_method.tex:101-107). -/
structure Params (K : Type) where
  kappa : K
  nt : ℕ
  nu : ℕ
  ns : ℕ
  theta : ℕ

/-- Stored data of one product state `(q, b)` in one repetition:
`Ŵ^j(q,b)`, `p^j(q,b)` and `S^{r,j}(q,b)` for `r = 0, 1, …`. -/
structure Node (K Sym : Type) (h : ℕ) where
  What : K
  p : K
  S : ℕ → Finset (Atom Sym h)

/-- State of one repetition `j`: `fail^j` and all product-state data. -/
structure Rep (Q K Sym : Type) (h : ℕ) where
  fail : Bool
  node : UState Q → Option (Fin h) → Node K Sym h

/-- What `precompute` returns: the parameter block and the `n_u` repetitions, in
order `j = 0, …, n_u - 1`. -/
structure PreState (Q K Sym : Type) (h : ℕ) where
  par : Params K
  reps : List (Rep Q K Sym h)

variable {Sym Q K : Type} [Fintype Sym] [DecidableEq Sym] [Fintype Q] [LinearOrder Q]
  {h : ℕ} [Field K] [LinearOrder K] [FloorSemiring K]

/-! ### Parameters -/

/-- `κ, n_t, n_u ← ε/(6+ε), ⌈8 log(16 h |Q^u|)⌉, ⌈8 log(1/δ)⌉` and
`n_s, θ ← ⌈16(n+1)/(κ²(1-κ))⌉, ⌈16(1+κ) n_s n_t h |Q^u|⌉`
(sections/4_method.tex:101-107). `log` is the natural logarithm. -/
def params (log : K → K) (ε δ : K) (n hh cardQu : ℕ) : Params K :=
  let κ : K := ε / (6 + ε)
  let nt : ℕ := ⌈8 * log (16 * (hh : K) * (cardQu : K))⌉₊
  let nu : ℕ := ⌈8 * log (1 / δ)⌉₊
  let ns : ℕ := ⌈16 * ((n : K) + 1) / (κ ^ 2 * (1 - κ))⌉₊
  let θ : ℕ := ⌈16 * (1 + κ) * (ns : K) * (nt : K) * (hh : K) * (cardQu : K)⌉₊
  { kappa := κ, nt := nt, nu := nu, ns := ns, theta := θ }

/-! ### The unrolled automaton `A^u` -/

/-- States of `A` reachable from `q₀` by some word of length `ℓ`. -/
def layerStates (A : Constraint Sym Q) : ℕ → Finset Q
  | 0 => {A.start}
  | l + 1 => (layerStates A l).biUnion fun q => Finset.univ.biUnion fun a => A.step q a

/-- Layer `Q^ℓ` of `A^u`: `{q₀⁰}` at `ℓ = 0`, forward-reachable copies for `0 < ℓ < n`,
`{q_F^n}` at `ℓ = n`. -/
def layer (A : Constraint Sym Q) (n l : ℕ) : Finset (UState Q) :=
  if l < n then (layerStates A l).image (UState.mid l)
  else if l = n then {UState.final} else ∅

/-- `|Q^u|`, counting `q₀⁰` and `q_F^n`. -/
def cardQu (A : Constraint Sym Q) (n : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (n + 1), (layer A n l).card

/-- Successors in `T^u` of `q^ℓ` (for `q^ℓ ∈ Q^u`, `ℓ < n`) on symbol `a`. -/
def succ (A : Constraint Sym Q) (n l : ℕ) (q : Q) (a : Sym) : Finset (UState Q) :=
  if l + 1 < n then (A.step q a).image (UState.mid (l + 1))
  else if l + 1 = n ∧ (A.step q a ∩ A.accept).Nonempty then {UState.final} else ∅

/-- `w ∈ L(u, q_F^n)` in `A^u` (for `u ∈ Q^u`). -/
def accepts (A : Constraint Sym Q) (n : ℕ) : UState Q → List Sym → Bool
  | .final, w => w.isEmpty
  | .mid l q, w => decide (l < n ∧ l + w.length = n ∧ (A.evalFrom {q} w ∩ A.accept).Nonempty)

/-- `first(q, a, x')`: the least `q' ∈ Q^{ℓ+1}` with `(q, a, q') ∈ T^u` and
`x' ∈ L(q', q_F^n)`, if any. -/
def firstSucc (A : Constraint Sym Q) (n l : ℕ) (q : Q) (a : Sym) (x' : List Sym) :
    Option (UState Q) :=
  if l + 1 < n then
    let C := (A.step q a).filter fun q' => accepts A n (.mid (l + 1) q') x' = true
    if hC : C.Nonempty then some (.mid (l + 1) (C.min' hC)) else none
  else if UState.final ∈ succ A n l q a ∧ accepts A n .final x' = true then some .final
  else none

/-- `first(R, x)`: the least `q ∈ R ⊆ Q^ℓ` with `x ∈ L(q, q_F^n)`, if any. -/
def firstIn (A : Constraint Sym Q) (n l : ℕ) (R : Finset Q) (x : List Sym) : Option Q :=
  let C := R.filter fun q => accepts A n (.mid l q) x = true
  if hC : C.Nonempty then some (C.min' hC) else none

/-- Hidden-label sets: `H₀ = {λ}`, `H_ℓ = [h]` for `ℓ ≥ 1`. -/
def labels (hh l : ℕ) : List (Option (Fin hh)) :=
  if l = 0 then [none] else (List.finRange hh).map some

/-- `productiveAux k u b`: `E(u, b) ≠ ∅` computed with fuel `k` (`k = n - ℓ` suffices);
the terminal state counts as productive (it terminates every productive path). -/
def productiveAux (A : Constraint Sym Q) (M : HMMParams K Sym h) (n : ℕ) :
    ℕ → UState Q → Option (Fin h) → Bool
  | _, .final, _ => true
  | 0, .mid _ _, _ => false
  | k + 1, .mid l q, b =>
      decide (∃ a : Sym, ∃ u ∈ succ A n l q a, ∃ b' : Fin h,
        0 < M.psi a b b' ∧ productiveAux A M n k u (some b') = true)

/-- Productive edges `E_ℓ(q, b)` (sections/3_canonical_runs.tex):
`(a, u, b')` with `(q^ℓ, a, u) ∈ T^u`, `ψ(a, b, b') > 0`, and `u = q_F^n` or
`E_{ℓ+1}(u, b') ≠ ∅`. -/
def edges (A : Constraint Sym Q) (M : HMMParams K Sym h) (n l : ℕ) (q : Q)
    (b : Option (Fin h)) : Finset (Edge Sym Q h) :=
  Finset.univ.biUnion fun a => (succ A n l q a).biUnion fun u =>
    (Finset.univ.filter fun b' =>
      0 < M.psi a b b' ∧ productiveAux A M n (n - (l + 1)) u (some b') = true).image
      fun b' => (a, u, b')

/-! ### Small executable helpers -/

/-- The median used by the algorithm: the lower median of the sorted list
(`0` on the empty list, which the algorithm never produces). -/
def median (zs : List K) : K :=
  (zs.mergeSort fun a b => decide (a ≤ b)).getD ((zs.length - 1) / 2) 0

/-- Block means `M^t = (∑_{r in block t} c_r) / (n_s ρ)` for `t = 0, …, n_t - 1`,
block `t` being `r ∈ [n_s t, n_s (t+1))`. -/
def blockMeans (count : ℕ → ℕ) (ns nt : ℕ) (ρ : K) : List K :=
  (List.range nt).map fun t =>
    ((∑ r ∈ Finset.Ico (ns * t) (ns * (t + 1)), count r : ℕ) : K) / ((ns : K) * ρ)

/-- Run a monadic computation for each index of `Fin k`, in order, collecting results. -/
def ofFnM {m : Type → Type} [Monad m] {α : Type} : (k : ℕ) → (Fin k → m α) → m (Fin k → α)
  | 0, _ => pure Fin.elim0
  | k + 1, f => do
      let a ← f 0
      let rest ← ofFnM k fun i => f i.succ
      pure (Fin.cons a rest : Fin (k + 1) → α)

/-! ### HMM posteriors (forward algorithm) -/

/-- Forward vector after reading `x`: `forward M x (some b) = P(x_{1:ℓ}, y_ℓ = b)`;
the `none` entry is the empty-prefix start (`1` before any symbol, `0` after). -/
def forward (M : HMMParams K Sym h) (x : List Sym) : Option (Fin h) → K :=
  x.foldl (fun v a b' => match b' with
      | none => 0
      | some b' => ∑ b : Option (Fin h), v b * M.psi a b b')
    (fun b => if b = none then 1 else 0)

/-- `P_hmm(x_{1:ℓ})`, by the forward algorithm. -/
def likelihood (M : HMMParams K Sym h) (x : List Sym) : K :=
  ∑ b : Option (Fin h), forward M x b

/-- `P_hmm(y_ℓ = b | x_{1:ℓ})`. -/
def posterior (M : HMMParams K Sym h) (x : List Sym) (b : Fin h) : K :=
  forward M x (some b) / likelihood M x

/-! ### `estimateAndSample` (Algorithm `alg:weighted-estimate-sample`) -/

/-- Default product-state data `Ŵ, p, S = 0, 1, ∅` (precompute.5). -/
def Node.default : Node K Sym h := ⟨0, 1, fun _ => ∅⟩

/-- Terminal data `Ŵ, p, S = 1, 1, {(λ, λ)}` (precompute.6). -/
def Node.terminal : Node K Sym h := ⟨1, 1, fun _ => {([], [])}⟩

/-- `fail^j ← 0` and the default/terminal initialisation (precompute.4–6). -/
def Rep.init : Rep Q K Sym h where
  fail := false
  node u b := match u, b with
    | .final, some _ => Node.terminal
    | _, _ => Node.default

/-- One product state `(q^ℓ, b)` of `estimateAndSample(q, j, ℓ)`
(sections/4_method.tex:38-90): skip if `E_ℓ(q,b) = ∅`; otherwise common rate,
expand-and-reduce, canonical union, block means, median, rate update, final reduce. -/
def updateNode {m : Type → Type} [Monad m] (rnd : Random m K) (A : Constraint Sym Q)
    (M : HMMParams K Sym h) (n : ℕ) (par : Params K) (l : ℕ) (q : Q)
    (rep : Rep Q K Sym h) (b : Option (Fin h)) : m (Node K Sym h) :=
  let E := edges A M n l q b
  if hE : E.Nonempty then
    let child : Edge Sym Q h → Node K Sym h := fun e => rep.node e.2.1 (some e.2.2)
    -- ρ^j(q,b) ← min over E_ℓ(q,b) of p^j(qᵢ,b') / ψ(a,b,b')
    let ρ : K := E.inf' hE fun e => (child e).p / M.psi e.1 b e.2.2
    do
      -- for r: S̄^{r,j}(a,q,qᵢ,b') ← reduce((a,b')·S^{r,j}(qᵢ,b'), ρψ(a,b,b')/p^j(qᵢ,b')),
      -- then Ŝ^{r,j}(q,b) ← canonical union (keep only atoms with first(q,a,x') = qᵢ)
      let Shat ← (List.range (par.ns * par.nt)).mapM fun r => do
        let cand : Finset (Edge Sym Q h × Atom Sym h) :=
          E.biUnion fun e => ((child e).S r).image fun z => (e, (e.1 :: z.1, e.2.2 :: z.2))
        let kept ← rnd.reduce cand fun ez => ρ * M.psi ez.1.1 b ez.1.2.2 / (child ez.1).p
        pure ((kept.filter fun ez => firstSucc A n l q ez.1.1 ez.2.1.tail = some ez.1.2.1).image
          Prod.snd)
      -- block means and their median
      let What : K := median (blockMeans (fun r => (Shat.getD r ∅).card) par.ns par.nt ρ)
      -- p^j(q,b) ← min(ρ, Ŵ⁻¹), with 0⁻¹ = +∞
      let p : K := if What = 0 then ρ else min ρ What⁻¹
      -- S^{r,j}(q,b) ← reduce(Ŝ^{r,j}(q,b), p/ρ)
      let S ← (List.range (par.ns * par.nt)).mapM fun r =>
        rnd.reduce (Shat.getD r ∅) fun _ => p / ρ
      pure ⟨What, p, fun r => S.getD r ∅⟩
  else pure (rep.node (.mid l q) b)

/-- `estimateAndSample(q, j, ℓ)`: `updateNode` for every `b ∈ H_ℓ`, writing the
result into `(q^ℓ, b)`. -/
def estimateAndSample {m : Type → Type} [Monad m] (rnd : Random m K)
    (A : Constraint Sym Q) (M : HMMParams K Sym h) (n : ℕ) (par : Params K) (l : ℕ)
    (q : Q) (rep : Rep Q K Sym h) : m (Rep Q K Sym h) :=
  (labels h l).foldlM (fun rep' b => do
      let nd ← updateNode rnd A M n par l q rep' b
      pure { rep' with
        node := fun u b'' => if u = .mid l q ∧ b'' = b then nd else rep'.node u b'' })
    rep

/-! ### `precompute` (Algorithm `alg:hmm-weighted-count-nfa`) -/

/-- Total number of stored samples `∑_r ∑_{k=0}^n ∑_{q ∈ Q^k} ∑_{b ∈ H_k} |S^{r,j}(q,b)|`
(precompute.8), terminal sets included. -/
def total (A : Constraint Sym Q) (n : ℕ) (par : Params K) (rep : Rep Q K Sym h) : ℕ :=
  ∑ l ∈ Finset.range (n + 1), ∑ u ∈ layer A n l,
    ((labels h l).map fun b =>
      ∑ r ∈ Finset.range (par.ns * par.nt), ((rep.node u b).S r).card).sum

/-- The calls `estimateAndSample(q, j, ℓ)` in order: `ℓ = n-1, …, 0`, and `q ∈ Q^ℓ`
increasing (precompute.7). -/
def schedule (A : Constraint Sym Q) (n : ℕ) : List (ℕ × Q) :=
  (List.range n).reverse.flatMap fun l => ((layerStates A l).sort (· ≤ ·)).map fun q => (l, q)

/-- One repetition: run the scheduled calls, testing the budget after each one; on
`total ≥ θ` set `fail^j ← 1` and stop (go to repetition `j+1`). -/
def runRep {m : Type → Type} [Monad m] (rnd : Random m K) (A : Constraint Sym Q)
    (M : HMMParams K Sym h) (n : ℕ) (par : Params K) :
    List (ℕ × Q) → Rep Q K Sym h → m (Rep Q K Sym h)
  | [], rep => pure rep
  | (l, q) :: rest, rep => do
      let rep' ← estimateAndSample rnd A M n par l q rep
      if par.theta ≤ total A n par rep' then pure { rep' with fail := true }
      else runRep rnd A M n par rest rep'

/-- `precompute(A, n, ε, δ)`: unroll, set the parameters, and run the `n_u`
independent repetitions. -/
def precompute {m : Type → Type} [Monad m] (rnd : Random m K) (log : K → K)
    (A : Constraint Sym Q) (M : HMMParams K Sym h) (n : ℕ) (ε δ : K) :
    m (PreState Q K Sym h) := do
  let par := params log ε δ n h (cardQu A n)
  let reps ← (List.range par.nu).mapM fun _ => runRep rnd A M n par (schedule A n) Rep.init
  pure ⟨par, reps⟩

/-! ### `compute` (Algorithm `alg:hmm-weighted-prefix-estimate`) -/

/-- `P̂^j(α | x_{1:ℓ})` for one repetition (compute.4–10): `0` if `fail^j`; otherwise
`∑_{b ∈ H_ℓ} P(y_ℓ = b | x_{1:ℓ}) Ŵ_R^j(b)`. `R` is `R(x_{1:ℓ})` as a set of
`A`-states (all at layer `ℓ`). -/
def estimateRep {m : Type → Type} [Monad m] (rnd : Random m K) (A : Constraint Sym Q)
    (M : HMMParams K Sym h) (n : ℕ) (par : Params K) (x : List Sym) (R : Finset Q)
    (rep : Rep Q K Sym h) : m K :=
  if rep.fail = true then pure 0 else do
    let l := x.length
    let terms ← (List.finRange h).mapM fun b => do
      -- R_b^+ ← {q ∈ R | E_ℓ(q,b) ≠ ∅}
      let Rb := R.filter fun q => (edges A M n l q (some b)).Nonempty
      if hR : Rb.Nonempty then
        let pq : Q → K := fun q => (rep.node (.mid l q) (some b)).p
        -- ρ_R^j(b) ← min_{q ∈ R_b^+} p^j(q,b)
        let ρR : K := Rb.inf' hR pq
        -- for r: S̄_R^{r,j}(q,b) ← reduce(S^{r,j}(q,b), ρ_R/p^j(q,b)), then
        -- S̃_R^{r,j}(b) ← ⋃_q {(x,y) ∈ S̄_R^{r,j}(q,b) | first(R, x) = q}
        let St ← (List.range (par.ns * par.nt)).mapM fun r => do
          let cand : Finset (Q × Atom Sym h) :=
            Rb.biUnion fun q => ((rep.node (.mid l q) (some b)).S r).image fun z => (q, z)
          let kept ← rnd.reduce cand fun qz => ρR / pq qz.1
          pure ((kept.filter fun qz => firstIn A n l R qz.2.1 = some qz.1).image Prod.snd)
        -- Ŵ_R^j(b) ← median of block means
        let WR : K := median (blockMeans (fun r => (St.getD r ∅).card) par.ns par.nt ρR)
        pure (posterior M x b * WR)
      else pure 0
    pure terms.sum

/-- `compute(x_{1:ℓ})`, `ℓ = x.length`: the terminal clause, the zero-likelihood
guard, then the outer median over all `n_u` repetitions (failed ones valued `0`). -/
def compute {m : Type → Type} [Monad m] (rnd : Random m K) (A : Constraint Sym Q)
    (M : HMMParams K Sym h) (n : ℕ) (st : PreState Q K Sym h) (x : List Sym) : m K :=
  let R := A.evalFrom {A.start} x
  -- ℓ = n: return 1_{q_F^n ∈ R(x_{1:n})}, i.e. some reached state is final
  if x.length = n then pure (if (R ∩ A.accept).Nonempty then 1 else 0)
  else if likelihood M x = 0 then pure 0
  else do
    let ests ← st.reps.mapM (estimateRep rnd A M n st.par x R)
    pure (median ests)

/-! ### The experiment of `thm:prefix-accuracy` -/

/-- One `precompute(A, n, ε, δ)`, then `compute(x_{1:ℓ})` for `ℓ = 1, …, n` (entry `ℓ-1`
of the result), each with its own fresh randomness, all from the same precomputation. -/
def prefixQueries {m : Type → Type} [Monad m] (rnd : Random m K) (log : K → K)
    (A : Constraint Sym Q) (M : HMMParams K Sym h) (n : ℕ) (ε δ : K) (x : Fin n → Sym) :
    m (Fin n → K) := do
  let st ← precompute rnd log A M n ε δ
  ofFnM n fun l => compute rnd A M n st ((List.ofFn x).take (l.val + 1))

/-! ### Generation loop (Algorithm `alg:overview`) — shared, not observed here -/

/-- States from which some word of length exactly `k` reaches a final state. -/
def coReach (A : Constraint Sym Q) : ℕ → Finset Q
  | 0 => A.accept
  | k + 1 => Finset.univ.filter fun q => ∃ a : Sym, (A.step q a ∩ coReach A k).Nonempty

/-- The "fixed rule" fallback: the lexicographically least word of length `k` leading
from the state set `S` to a final state (empty if there is none). -/
def completion [LinearOrder Sym] (A : Constraint Sym Q) : ℕ → Finset Q → List Sym
  | 0, _ => []
  | k + 1, S =>
      let C := Finset.univ.filter fun a : Sym => (A.evalFrom S [a] ∩ coReach A k).Nonempty
      if hC : C.Nonempty then
        let a := C.min' hC
        a :: completion A k (A.evalFrom S [a])
      else []

/-- The generation loop of Algorithm `alg:overview` (sections/4_method.tex:8-29):
precompute once; for `ℓ = 1, …, n` compute `P̂(α | x_{1:ℓ-1}·a)` for every `a`; if the
normaliser `Γ̂(x_{1:ℓ-1}) = ∑_a P_lm(a | x) P̂(α | x·a)` is `0`, return the fallback
completion; otherwise draw `x_ℓ ∝ P_lm(x_ℓ | x) P̂(α | x·x_ℓ)` with `draw`. -/
def generate [LinearOrder Sym] {m : Type → Type} [Monad m] (rnd : Random m K)
    (draw : (Sym → K) → m Sym) (log : K → K) (A : Constraint Sym Q)
    (M : HMMParams K Sym h) (n : ℕ) (ε δ : K) (lm : List Sym → Sym → K) : m (List Sym) := do
  let st ← precompute rnd log A M n ε δ
  let syms := (Finset.univ : Finset Sym).sort (· ≤ ·)
  let rec loop : ℕ → List Sym → m (List Sym)
    | 0, x => pure x
    | k + 1, x => do
        let ests ← syms.mapM fun a => do
          let v ← compute rnd A M n st (x ++ [a])
          pure (a, v)
        let w : Sym → K := fun a => lm x a * ((ests.lookup a).getD 0)
        let Γ : K := (syms.map w).sum
        if Γ = 0 then pure (x ++ completion A (n - x.length) (A.evalFrom {A.start} x))
        else do
          let a ← draw w
          loop k (x ++ [a])
  loop n []

end NFALM.Program
