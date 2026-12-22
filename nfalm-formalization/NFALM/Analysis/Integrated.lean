import NFALM.Analysis.CoreLaw
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Ω ι : Type}

theorem average_bound [Fintype ι] (P : PMF Ω) (w : ι → ℝ) (f : Ω → ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hf : ∀ t i, 0 ≤ f t i)
    (hb : ∀ i, ex P (fun t => ENNReal.ofReal (f t i)) ≤ ENNReal.ofReal C) :
    ex P (fun t => ENNReal.ofReal (∑ i, w i * f t i)) ≤ ENNReal.ofReal C := by
  simp_rw [fun t => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hw i) (hf t i)),
    ENNReal.ofReal_mul (hw _)]
  rw [ex_sum_finite P _ (fun i t => ENNReal.ofReal (w i) * ENNReal.ofReal (f t i))]
  simp_rw [ex_const_mul]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i)
    (show 0 ≤ ENNReal.ofReal (w i) from zero_le))).trans_eq ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one,one_mul]

theorem integrated_bad [Fintype ι] (P : PMF Ω) (p : Kernel ι) (R : Ω → Ratios ι)
    (n : ℕ) (hn : 0 < n) (κ : ℝ) (hk : 0 < κ)
    (he : ∀ k < n, ∀ x a, ex P (fun t => ENNReal.ofReal ((R t k x a - 1)^2)) ≤
      ENNReal.ofReal (κ^2/8)) :
    P.toOuterMeasure {t | 2*n*κ^2 < integrated p (R t) (fun z => z^2) n} ≤
      ENNReal.ofReal (1/16) := by
  let g := fun k t => ∑ x, p.law k x * ∑ a, p.prob k x a * (R t k x a - 1)^2
  have h0 (k t x) : 0 ≤ ∑ a, p.prob k x a * (R t k x a - 1)^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg _ _ _) (sq_nonneg _)
  have hg (k t) : 0 ≤ g k t := Finset.sum_nonneg fun x _ =>
    mul_nonneg (p.law_nonneg _ _) (h0 k t x)
  have h1 (k) (hl : k ∈ Finset.range n) :
      ex P (fun t => ENNReal.ofReal (g k t)) ≤ ENNReal.ofReal (κ^2/8) := by
    apply average_bound P (p.law k) (fun t x => ∑ a, p.prob k x a * (R t k x a - 1)^2) _
      (p.law_nonneg k) (p.law_total k) (h0 k)
    intro x
    exact average_bound P (p.prob k x) (fun t a => (R t k x a-1)^2) _
      (p.nonneg k x) (p.total k x) (fun _ _ => sq_nonneg _) (he k (Finset.mem_range.mp hl) x)
  let c := ENNReal.ofReal (2*n*κ^2)
  apply (ENNReal.mul_le_mul_iff_left (show c ≠ 0 by unfold c; positivity) ENNReal.ofReal_ne_top).mp
  refine (markov_ex P _ c (fun t => ∑ k ∈ Finset.range n, ENNReal.ofReal (g k t)) ?_).trans ?_
  · intro t ht
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i t)]
    exact ENNReal.ofReal_le_ofReal (le_of_lt ht)
  · rw [ex_sum_finite P _ (fun k t => ENNReal.ofReal (g k t))]
    refine (Finset.sum_le_sum h1).trans_eq ?_
    unfold c
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] [Fintype Q] {h : ℕ}

/-- Lemma 3. This holds for any fixed reference law on prefixes. -/
theorem integrated_one_core (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (hn : 0 < n)
    (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (p : Kernel Sym) :
    (core A M n ε δ).toOuterMeasure {t | 2*n*(ε/(6+ε))^2 <
      integrated p (tableRatio A M n t) (fun z => z^2) n} ≤ ENNReal.ofReal (3/16) := by
  let par := thePar (h := h) A n ε δ
  let bad := {t | 2*n*(ε/(6+ε))^2 < integrated p (tableRatio A M n t) (fun z => z^2) n}
  have he0 := he.1
  have hk : 0 < ε/(6+ε) := by positivity
  have hu : ε/(6+ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1 := sub_pos.mpr hu
  have hh := hidden_pos M
  have hq : 0 < cardQu A n := by
    unfold cardQu
    rw [Finset.sum_range_succ]
    simp [layer]
  have hlog : 0 < Real.log (16 * (h:ℝ) * (cardQu A n : ℝ)) := by
    apply Real.log_pos
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hq' : (1:ℝ) ≤ cardQu A n := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (cardQu A n : ℝ))]
  have ht : 0 < par.nt := Nat.ceil_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 8) hlog)
  have hs : 0 < par.ns := by
    unfold par thePar params
    dsimp only
    exact Nat.ceil_pos.mpr (by positivity)
  have hc := state_estimates_of_moments A M n ε δ he hh
    (state_witness A M n par ⟨hk.le,hu⟩ hs)
  have ho := oracle_overflow_main A M n ε δ he
  have hi : (idealCore A M n par).toOuterMeasure bad ≤ ENNReal.ofReal (1/16) :=
    integrated_bad _ p (tableRatio A M n) n hn _ hk
      (table_mse A M n par ⟨hk,hu⟩ ht (Nat.le_ceil _))
  let loss := fun s => (tableDraw A M n par s).toOuterMeasure bad
  have h := oracle_loss_bound A M n par (schedule A n) Rep.init loss
    (fun _ => probability_le_one _ _)
  rw [idealCore, PMF.toOuterMeasure_bind_apply] at hi
  rw [core,PMF.toOuterMeasure_bind_apply]
  refine h.trans ((add_le_add (add_le_add hc ho) hi).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

#print axioms integrated_one_core
end
end NFALM.Analysis
