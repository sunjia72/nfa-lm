import NFALM.Model.Run
import NFALM.Model.Prior
import NFALM.Analysis.TheoremProof

/-!
# NFALM — `thm:prefix-accuracy` (sections/5_proof_sketch.tex:68-79)

> For any constraint `α`, `n ∈ ℕ⁺`, parameters `ε, δ`, and `x_{1:n} ∈ Σⁿ` satisfying
> `P_hmm(x_{1:n}) > 0`, with probability at least `1 - δ`, the following holds
> simultaneously for all `ℓ ∈ [n]`:
> `P̂_hmm(α | x_{1:ℓ}) ∈ (1 ± ε) P_hmm(α | x_{1:ℓ})`.

## How the statement is rendered

* **Constraint.** "Any constraint `α`" is rendered as any finite NFA with a single
  initial state, `A : Constraint Sym Q`, together with *any* total order on its states
  (`[LinearOrder Q]` is a binder; it is the order used by `first`). The regex-to-NFA
  front end is a non-goal; the parameters use `|Q^u|` of the NFA actually supplied.
* **HMM.** Any valid HMM `M : HMM Sym h` (nonnegative, stochastic; this forces `h ≥ 1`).
* **Parameters.** `0 < ε < 1` and `0 < δ < 1` are the paper's standing convention
  (sections/2_preliminaries.tex:10); the theorem itself says only "parameters `ε, δ`".
* **The fixed word.** `x : Fin n → Sym` and `hx` are bound *outside* the probability:
  the word is fixed before any randomness.
* **The probability.** Over `prefixQueryLaw A M n ε δ x` (`Model/Run.lean`): one run of
  the budgeted `precompute(A, n, ε, δ)` (all `n_u` repetitions, `θ` budget and `fail^j`
  fallback included), and from that single output `compute(x_{1:ℓ})` for every
  `ℓ = 1, …, n` with fresh independent compute-time randomness. `Pr` is
  `PMF.toOuterMeasure` of the event, which for a `PMF` is exactly the total mass of the
  event.
* **The event.** For every `l : Fin n` (prefix length `l + 1`, so `ℓ = n` is included):
  `(1 - ε) P ≤ est l ≤ (1 + ε) P` with `P = completionProb A M n x_{1:l+1}` (closed
  interval; when `P = 0` this forces `est l = 0`). Zero-completion prefixes and the
  terminal prefix are not split off.

No hypothesis beyond the paper's is added: in particular no `L_n(A) ≠ ∅`, no normaliser
assumption, no per-prefix positivity, no `0 < h`, `n_t ≥ 1`, `n_u ≥ 1`, reduce legality,
rate positivity, or any accuracy, coupling or moment fact. `Prior` is the (currently
empty) bundle of results borrowed from prior work.

## Notes for the proof (`Analysis/`), not part of the claim

* The paper's proof bounds the union only over `ℓ ≤ n - 1`; the case `ℓ = n` holds on
  every outcome (terminal clause of `compute`).
* `lem:fixed-sequence-one-core`'s displayed union bound
  `∑_{ℓ=1}^{n-1} |H_ℓ| / (16 h |Q^u|) ≤ 1/16` needs `n - 1 ≤ |Q^u|`, which fails when
  a middle layer of `A^u` is empty (e.g. `n = 10`, states reachable only at depth 1,
  `|Q^u| = 3`, sum `= 3/16`). The lemma's conclusion survives by summing only over
  pairs `(ℓ, b)` with `W_R(b) > 0` (if one exists, every layer is nonempty and
  `|Q^u| ≥ n + 1`).
* The proof uses `P[(C^j)^c] ≤ 1/8`, which needs `lem:state-estimates` (`P[A^j] ≤ 1/16`)
  in addition to the cited `lem:sample-overflow`.
-/

set_option autoImplicit false

namespace NFALM

/-- **`thm:prefix-accuracy`.** For every finite single-initial-state NFA `A` with any
total order on its states, every HMM `M`, every `n ≥ 1`, every `ε, δ ∈ (0, 1)` and every
fixed word `x_{1:n}` with `P_hmm(x_{1:n}) > 0`: with probability at least `1 - δ` over one
precomputation and independent compute-time randomness for each prefix, simultaneously
for all `ℓ ∈ [n]`,
`(1 - ε) P_hmm(α | x_{1:ℓ}) ≤ P̂_hmm(α | x_{1:ℓ}) ≤ (1 + ε) P_hmm(α | x_{1:ℓ})`. -/
theorem prefix_accuracy (hprior : Prior)
    {Sym : Type} [Fintype Sym] [DecidableEq Sym]
    {Q : Type} [Fintype Q] [LinearOrder Q] (A : Constraint Sym Q)
    {h : ℕ} (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin n → Sym) (hx : 0 < M.prefixProb (List.ofFn x)) :
    ENNReal.ofReal (1 - δ) ≤
      (prefixQueryLaw A M n ε δ x).toOuterMeasure
        {est | ∀ l : Fin n,
          (1 - ε) * completionProb A M n ((List.ofFn x).take (l.val + 1)) ≤ est l ∧
            est l ≤ (1 + ε) * completionProb A M n ((List.ofFn x).take (l.val + 1))} := by
    exact NFALM.Analysis.prefixAccuracy hprior (Sym := Sym) (Q := Q) A (h := h) M n hn ε hε δ hδ x hx

end NFALM

#print axioms NFALM.prefix_accuracy
