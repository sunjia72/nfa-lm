import NFALM.Analysis.Generation
import NFALM.Analysis.Contamination

namespace NFALM
open Analysis Program
open scoped ENNReal Classical
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] [Fintype Q] {h : ℕ}

/-- Theorem 2. The outer draw fixes precomputation and the online coins at
every candidate prefix. The inner laws randomize only the generated tokens.
The estimate holds for every choice of fallback kernel. -/
theorem distribution_preservation (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (p fallback : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n p).law k x →
      0 < normalizer p (exactScore A M n) k x) :
    ENNReal.ofReal (1-δ) ≤ (ofFnM (thePar (h := h) A n ε δ).nu
      fun _ => core A M n ε δ).toOuterMeasure
      {v | tv ((approxGenerator A M n p fallback v).law n)
        ((exactGenerator A M n p).law n) ≤ n*ε} := by
  let N := (thePar (h := h) A n ε δ).nu
  have hN : 0 < N := Nat.ceil_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((one_lt_div hd.1).mpr hd.2)))
  refine distribution_of_core_bound (core A M n ε δ) (exactGenerator A M n p)
    n N he.1 hd (Nat.le_ceil _) (tableRatio A M n) (approxGenerator A M n p fallback)
    (fun v k x => normalizer p (tableEstimate A M n v) k x /
      normalizer p (exactScore A M n) k x)
    (integrated_one_core A M n hn ε δ he (exactGenerator A M n p)) ?_
  intro v hvs k hk x ha hx a
  exact score_identity A M n p fallback ε δ hN v
    (fun j => marginal_support hvs (fun v => v j)
      (ofFnM_marginal N (fun _ => core A M n ε δ) j)) k hk x ha (hΓ k hk x hx) a

#print axioms distribution_preservation
end NFALM
