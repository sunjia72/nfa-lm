import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic

/-!
# NFALM — shared vocabulary and the quantity of `thm:prefix-accuracy`

This file fixes the paper's objects (sections/2_preliminaries.tex:4-27,
sections/3_canonical_runs.tex) at the level the theorem statement needs them, and
defines the one quantity the theorem is about: the exact HMM completion probability
`P_hmm(α | x_{1:ℓ})`.

## Encoding decisions

* **Constraint.** The paper's "constraint `α`" is consumed by the algorithm as an NFA
  `A = (Q, Σ, T, q₀, F)` with a single initial state (sections/2_preliminaries.tex:18-19,
  sections/4_method.tex:8). `Constraint Sym Q` carries `T` as a finite successor map,
  `q₀` and `F`. The state type `Q` and its total order (used by the paper's `first`)
  are *binders of the theorem*, so every finite NFA and every order on its states is
  covered. The regex-to-NFA (Glushkov) front end is out of scope.
  `L_n(A)` is stated against Mathlib's `NFA.accepts` through `Constraint.toNFA`, so the
  language is library vocabulary rather than a re-implementation.
* **HMM.** `HMMParams K Sym h` is the bare numeric data (initial vector, transition
  and emission matrices) over an arbitrary scalar type `K`; the executable algorithm in
  `Model/Program.lean` is written over such a `K` (exact real arithmetic is not
  computable in Lean, so the program is polymorphic and `Model/Run.lean` instantiates it
  at `ℝ`). `HMM Sym h` is the paper's HMM: real data plus nonnegativity and
  sum-to-one (sections/2_preliminaries.tex:5-6). Sum-to-one of `init` forces `h ≥ 1`.
* **Edge weight `ψ`.** `HMMParams.psi a b b'` is the paper's `ψ(a, b, b')`
  (sections/3_canonical_runs.tex), with the hidden label `b : Option (Fin h)` and
  `none` playing the role of the initial label `λ` (`H₀ = {λ}`).
* **Marginal.** `HMMParams.prefixProb x = ∑_{y ∈ [h]^{|x|}} ∏ᵢ ψ(xᵢ, yᵢ₋₁, yᵢ)` with
  `y₀ = λ`: the paper's `P_hmm(x_{1:ℓ}) = ∑_y P(x_{1:ℓ}, y_{1:ℓ})`
  (sections/2_preliminaries.tex:5). The same definition is used in the numerator and
  denominator of the completion probability.

## Correspondence ledger

| paper | Lean |
|---|---|
| NFA `A = (Q, Σ, T, q₀, F)`, fixed state order | `Constraint Sym Q` + theorem binders `[Fintype Q] [LinearOrder Q]` |
| `δ̂(S, w)` (subset run), `L_n(A)` | `Constraint.evalFrom`, `Constraint.lang A n` |
| HMM `P_hmm` with `h` hidden states | `HMM Sym h` (data `HMMParams ℝ Sym h`) |
| `ψ(a, b, b')`, `H₀ = {λ}` | `HMMParams.psi`, `none : Option (Fin h)` |
| `P_hmm(x_{1:ℓ})` | `HMMParams.prefixProb` |
| `P_hmm(α | x_{1:ℓ})` incl. conventions at `ℓ = n` and zero likelihood (sections/99_appendix.tex:426-435) | `completionProb` |

Not defined here (they are proof vocabulary, used only by `Analysis/`): the atom sets
`Z(q)`, weights `w`, `W(q,b)`, `W_R(b)`, the processes `N^j`, `N^{*,j}` and the events
`A^j, B^j, C^j, E_ℓ^j`. The unrolled automaton, productive edges, `first`, the
parameter block, `reduce` and `median` are executable and live in `Model/Program.lean`.
-/

set_option autoImplicit false

namespace NFALM

/-! ## Vocabulary -/

/-- A constraint NFA `A = (Q, Σ, T, q₀, F)` with a single initial state
(sections/2_preliminaries.tex:18-19). `step q a` is the finite set
`{q' | (q, a, q') ∈ T}`. -/
structure Constraint (Sym Q : Type) where
  /-- Transition relation `T`, as the finite set of `a`-successors of each state. -/
  step : Q → Sym → Finset Q
  /-- The single initial state `q₀`. -/
  start : Q
  /-- The set of final states `F`. -/
  accept : Finset Q

namespace Constraint

variable {Sym Q : Type}

/-- The subset run `δ̂(S, w)`: the states reachable from some state of `S` by reading
`w` (the fold of Mathlib's `NFA.evalFrom`, over finite sets). -/
def evalFrom [DecidableEq Q] (A : Constraint Sym Q) (S : Finset Q) (w : List Sym) :
    Finset Q :=
  w.foldl (fun T a => T.biUnion fun q => A.step q a) S

/-- `L_n(A)`: the accepted words of length exactly `n`
(sections/2_preliminaries.tex:18-19). -/
def lang [DecidableEq Q] (A : Constraint Sym Q) (n : ℕ) : Set (List Sym) :=
  {w | w.length = n ∧ (A.evalFrom {A.start} w ∩ A.accept).Nonempty}

end Constraint

/-- The numeric data of an HMM with `h` hidden states over scalars `K`: initial vector
`P(y₁ = i)`, transition matrix `P(yₗ = j | yₗ₋₁ = i)` and emission matrix
`P(xₗ = a | yₗ = i)`. No validity conditions; see `HMM`. -/
structure HMMParams (K Sym : Type) (h : ℕ) where
  /-- `init i = P(y₁ = i)`. -/
  init : Fin h → K
  /-- `trans i j = P(yₗ = j | yₗ₋₁ = i)`. -/
  trans : Fin h → Fin h → K
  /-- `emit i a = P(xₗ = a | yₗ = i)`. -/
  emit : Fin h → Sym → K

/-- A hidden Markov model (sections/2_preliminaries.tex:5-6): real, nonnegative,
stochastic initial vector, row-stochastic transition and emission matrices. -/
structure HMM (Sym : Type) [Fintype Sym] (h : ℕ) extends HMMParams ℝ Sym h where
  init_nonneg : ∀ i, 0 ≤ init i
  init_sum : ∑ i, init i = 1
  trans_nonneg : ∀ i j, 0 ≤ trans i j
  trans_sum : ∀ i, ∑ j, trans i j = 1
  emit_nonneg : ∀ i a, 0 ≤ emit i a
  emit_sum : ∀ i, ∑ a, emit i a = 1

namespace HMMParams

variable {K Sym : Type} {h : ℕ}

/-- The paper's edge weight `ψ(a, b, b')` (sections/3_canonical_runs.tex):
`ψ(a, λ, b') = P(b') P(a | b')` and `ψ(a, b, b') = P(b' | b) P(a | b')`.
The label `none` is `λ`. -/
def psi [Mul K] (M : HMMParams K Sym h) (a : Sym) : Option (Fin h) → Fin h → K
  | none, b' => M.init b' * M.emit b' a
  | some b, b' => M.trans b b' * M.emit b' a

/-- `∏ᵢ ψ(xᵢ, yᵢ₋₁, yᵢ)` along a token word `x` and a hidden word `y`, starting from
the previous label `prev` (`none = λ` at the start). Words of different lengths get
weight `0`. -/
def pathWeight [CommSemiring K] (M : HMMParams K Sym h) :
    Option (Fin h) → List Sym → List (Fin h) → K
  | _, [], [] => 1
  | prev, a :: x, b :: y => M.psi a prev b * M.pathWeight (some b) x y
  | _, _, _ => 0

/-- The marginal `P_hmm(x_{1:ℓ}) = ∑_{y_{1:ℓ}} P(x_{1:ℓ}, y_{1:ℓ})`
(sections/2_preliminaries.tex:5). -/
def prefixProb [CommSemiring K] (M : HMMParams K Sym h) (x : List Sym) : K :=
  ∑ y : Fin x.length → Fin h, M.pathWeight none x (List.ofFn y)

end HMMParams

/-! ## The quantity -/

/-- **The exact HMM completion probability `P_hmm(α | x_{1:ℓ})`**, `ℓ = x.length`
(sections/2_preliminaries.tex:10-16, conventions sections/99_appendix.tex:426-435):

* at `ℓ = n` it is the indicator `1_{x ∈ L_n(A)}` (checked first, matching the
  terminal clause of the algorithm);
* if `P_hmm(x_{1:ℓ}) = 0` it is `0` (never triggered under the theorem's hypothesis);
* otherwise it is
  `(∑_{s ∈ Σ^{n-ℓ}, x·s ∈ L_n(A)} P_hmm(x·s)) / P_hmm(x)`.

The relative-accuracy interval `(1 ± ε)·P` of the theorem is closed, so a zero
completion probability demands an exactly zero estimate. -/
noncomputable def completionProb {Sym Q : Type} [Fintype Sym] [DecidableEq Q] {h : ℕ}
    (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (x : List Sym) : ℝ :=
  if x.length = n then (A.lang n).indicator 1 x
  else if M.prefixProb x = 0 then 0
  else (∑ s : Fin (n - x.length) → Sym,
      (A.lang n).indicator (fun w => M.prefixProb w) (x ++ List.ofFn s)) / M.prefixProb x

end NFALM
