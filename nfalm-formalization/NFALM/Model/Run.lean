import NFALM.Model.Program
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# NFALM — the random law of the algorithm

The program of `Model/Program.lean` draws all of its randomness through the primitive
`Random.reduce S p` ("add each `s ∈ S` with probability `p s`, independently",
sections/4_method.tex:208). This module gives that primitive its law and runs the
program in Mathlib's `PMF` monad, with exact real arithmetic (`K := ℝ`) and the natural
logarithm (`log := Real.log`).

* `reduceLaw S p` is the law of independent Bernoulli inclusions:
  `P[T] = ∏_{s ∈ T} p_s · ∏_{s ∈ S \ T} (1 - p_s)` for `T ⊆ S` (and `0` otherwise).
  Normalisation is proved here (`Finset.prod_add`). The rate is clamped to `[0, 1]`
  (`ENNReal.ofReal (min p 1)`); the paper only calls `reduce` with rates in `[0, 1]`,
  so the clamp is inactive on every execution — that *reduce-legality* invariant is a
  proof obligation for `Analysis/` (it is not an assumption anywhere).
* Every `reduce` call is a separate `PMF.bind`, so distinct calls are independent; in
  particular the `n_u` repetitions of `precompute` use independent coins, the
  compute-time coins are independent of the precomputation, and each prefix query
  `compute(x_{1:ℓ})` in `prefixQueryLaw` gets its own fresh coins. For the `n`
  distinct prefixes of one fixed word this is the same joint law as the paper's
  prefix-indexed randomness `G^j(x_{1:ℓ})` (sections/99_appendix.tex:415-425).
* `prefixQueryLaw A M n ε δ x` is the law of the theorem's experiment
  (sections/5_proof_sketch.tex:68-79): one `precompute(A, n, ε, δ)` and, from that one
  output, `compute(x_{1:ℓ})` for every `ℓ = 1, …, n` (coordinate `ℓ - 1`).
  The word `x` is a parameter, fixed before any randomness.

The generation loop's token sampler is not given a law here: `thm:prefix-accuracy`
does not observe the generation loop.
-/

set_option autoImplicit false

namespace NFALM

open scoped ENNReal

/-- Inclusion probability of one element of `reduce` at rate `p`, clamped to `[0, 1]`. -/
noncomputable def inclProb (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (min p 1)

/-- The law of `reduce`: each `s ∈ S` is kept independently with probability `p s`. -/
noncomputable def reduceLaw {α : Type} [DecidableEq α] (S : Finset α) (p : α → ℝ) :
    PMF (Finset α) :=
  ⟨fun T => if T ⊆ S then (∏ s ∈ T, inclProb (p s)) * ∏ s ∈ S \ T, (1 - inclProb (p s))
    else 0, by
    have hle : ∀ s, inclProb (p s) ≤ 1 := fun s =>
      ENNReal.ofReal_le_one.mpr (min_le_right _ _)
    have hsum : ∑ T ∈ S.powerset,
        (if T ⊆ S then (∏ s ∈ T, inclProb (p s)) * ∏ s ∈ S \ T, (1 - inclProb (p s))
          else 0) = 1 := by
      rw [Finset.sum_congr rfl fun T hT =>
          ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_powerset.mp hT)),
        ← Finset.prod_add]
      exact Finset.prod_eq_one fun s _ => add_tsub_cancel_of_le (hle s)
    have hhas := hasSum_sum_of_ne_finset_zero (α := ℝ≥0∞) (β := Finset α)
      (L := SummationFilter.unconditional _) (s := S.powerset)
      (f := fun T => if T ⊆ S then (∏ s ∈ T, inclProb (p s)) * ∏ s ∈ S \ T, (1 - inclProb (p s))
        else 0) fun T hT =>
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hT (Finset.mem_powerset.mpr h))
    rwa [hsum] at hhas⟩

/-- The randomness of the program, interpreted in `PMF`. -/
noncomputable def pmfRandom : Program.Random PMF ℝ := ⟨fun S p => reduceLaw S p⟩

/-- **The law of the experiment of `thm:prefix-accuracy`.** One run of
`precompute(A, n, ε, δ)`, then `compute(x_{1:ℓ})` for every `ℓ ∈ [n]` with fresh,
independent randomness per prefix; coordinate `l : Fin n` is the estimate
`P̂_hmm(α | x_{1:l+1})`. -/
noncomputable def prefixQueryLaw {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [Fintype Q]
    [LinearOrder Q] {h : ℕ} (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) : PMF (Fin n → ℝ) :=
  Program.prefixQueries pmfRandom Real.log A M.toHMMParams n ε δ x

end NFALM
