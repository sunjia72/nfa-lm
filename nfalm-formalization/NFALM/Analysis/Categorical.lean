import NFALM.Analysis.TotalVariation
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Proportional sampling by a linear scan. The running normalizer is
decreased by the current weight after each rejected token. A successful
trial stops the scan. Arithmetic and independent Bernoulli trials are
unit-cost operations. The order of the finite alphabet is fixed in advance. -/
namespace NFALM.Analysis
open scoped Classical ENNReal
noncomputable section
variable {Sym : Type}

/-- Bernoulli trial for the current token, with residual mass z. -/
private def trial (x z : ℝ) (h : 0 < z ∧ 0 ≤ x ∧ x ≤ z) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (x/z) else ENNReal.ofReal ((z-x)/z)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    rw [← ENNReal.ofReal_add (div_nonneg h.2.1 h.1.le)
      (div_nonneg (sub_nonneg.mpr h.2.2) h.1.le),← add_div,add_sub_cancel,div_self h.1.ne',
      ENNReal.ofReal_one])

/-- The default symbol is used only when the remaining mass is zero
or the inputs are outside the domain of the current step. -/
private def scanTokens (d : Sym) (w : Sym → ℝ) : List Sym → ℝ → PMF (Sym × ℕ)
  | [], _ => PMF.pure (d,0)
  | a :: xs, z =>
    if h : 0 < z ∧ 0 ≤ w a ∧ w a ≤ z then
      (trial (w a) z h).bind fun b =>
        if b then PMF.pure (a,1)
        else (scanTokens d w xs (z-w a)).map (fun t => (t.1,t.2+1))
    else PMF.pure (d,0)

private theorem scan_bound (d : Sym) (w : Sym → ℝ) (xs : List Sym)
    (z : ℝ) (v : Sym × ℕ) (hv : v ∈ (scanTokens d w xs z).support) : v.2 ≤ xs.length := by
  induction xs generalizing v z with
  | nil =>
    simp [scanTokens] at hv
    subst v; exact le_rfl
  | cons a xs ih =>
    rw [scanTokens] at hv
    split at hv
    · rw [PMF.mem_support_bind_iff] at hv
      obtain ⟨b,_,hv⟩ := hv
      split at hv
      · simp at hv
        subst v; simp
      · rw [PMF.mem_support_map_iff] at hv
        obtain ⟨t,ht,rfl⟩ := hv
        exact Nat.succ_le_succ (ih _ t ht)
    · simp at hv
      subst v; exact Nat.zero_le _

private theorem scan_step (d : Sym) (w : Sym → ℝ) (a : Sym) (xs : List Sym)
    (z : ℝ) (h : 0 < z ∧ 0 ≤ w a ∧ w a ≤ z) (b : Sym) :
    (scanTokens d w (a :: xs) z).map Prod.fst b * ENNReal.ofReal z =
      (if b = a then ENNReal.ofReal (w a) else 0) +
        (scanTokens d w xs (z-w a)).map Prod.fst b * ENNReal.ofReal (z-w a) := by
  have mul (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (x / z) * ENNReal.ofReal z =
      ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_mul (div_nonneg hx h.1.le), div_mul_cancel₀ _ h.1.ne']
  rw [scanTokens,dite_eq_left h,PMF.map_bind,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  simp only [trial,PMF.ofFintype_apply,ite_true,Bool.false_eq_true,ite_false,PMF.pure_map,
    PMF.pure_apply,PMF.map_comp,Function.comp_def,add_mul]
  rw [mul_right_comm (ENNReal.ofReal (w a / z)),mul _ h.2.1,
    mul_comm (ENNReal.ofReal ((z-w a)/z)),mul_assoc _ (ENNReal.ofReal ((z-w a)/z)),
    mul _ (sub_nonneg.mpr h.2.2)]
  split <;> simp

private theorem scan_law (d : Sym) (w : Sym → ℝ) (hw : ∀ a, 0 ≤ w a)
    (xs : List Sym) (hd : xs.Nodup) (z : ℝ) (hz : z = ∑ a ∈ xs.toFinset, w a) (b : Sym) :
    (scanTokens d w xs z).map Prod.fst b * ENNReal.ofReal z =
      if b ∈ xs then ENNReal.ofReal (w b) else 0 := by
  induction xs generalizing z with
  | nil =>
    simp at hz
    simp [hz]
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
    have hne : a ∉ xs.toFinset := by simpa using ha
    rw [List.toFinset_cons,Finset.sum_insert hne] at hz
    have hr : z-w a = ∑ i ∈ xs.toFinset, w i := by rw [hz,add_sub_cancel_left]
    have hle : w a ≤ z := by
      rw [hz]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hw i)
    by_cases hp : 0 < z
    · rw [scan_step d w a xs z ⟨hp,hw a,hle⟩ b,ih hd _ hr]
      by_cases he : b = a
      · subst b; simp [ha]
      · simp [he]
    · have h0 := le_antisymm (le_of_not_gt hp) ((hw a).trans hle)
      have hzero (hb : b ∈ a :: xs) : w b = 0 := by
        apply le_antisymm _ (hw _)
        rw [← h0]
        have hs : z = ∑ i ∈ (a :: xs).toFinset, w i := by
          rw [List.toFinset_cons,Finset.sum_insert hne,hz]
        rw [hs]
        exact Finset.single_le_sum (fun i _ => hw i) (List.mem_toFinset.mpr hb)
      by_cases hb : b ∈ a :: xs <;> simp [h0,hb,hzero]

variable [Fintype Sym]

/-- Fixed alphabet element for a branch of residual mass zero. -/
private def anchor (p : Kernel Sym) : Sym :=
  Classical.choice (show Nonempty Sym from by
    by_contra h
    have := not_nonempty_iff.mp h
    have h0 := p.total 0 Fin.elim0
    simp at h0)

/-- Count each Bernoulli trial. One initial sum and one nonnegativity
check suffice. Invalid weights are handled by a scan of the base law. -/
def countedDraw (p : Kernel Sym) (w : Sym → ℝ) : PMF (Sym × ℕ) :=
  let z := ∑ a, w a
  let xs := (Finset.univ : Finset Sym).toList
  if (∀ a, 0 ≤ w a) ∧ 0 < z then scanTokens (anchor p) w xs z
  else scanTokens (anchor p) (p.prob 0 Fin.elim0) xs 1

/-- The trials bound holds for every outcome, including the fallback. -/
theorem countedDraw_bound (p : Kernel Sym) (w : Sym → ℝ) (out : Sym × ℕ)
    (ho : out ∈ (countedDraw p w).support) : out.2 ≤ Fintype.card Sym := by
  unfold countedDraw at ho
  dsimp only at ho
  split at ho <;> simpa only [Finset.length_toList,Finset.card_univ] using scan_bound _ _ _ _ _ ho

def linearDraw (p : Kernel Sym) (w : Sym → ℝ) := (countedDraw p w).map Prod.fst

theorem linearDraw_apply (p : Kernel Sym) (w : Sym → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ht : 0 < ∑ a, w a) (a : Sym) :
    linearDraw p w a = ENNReal.ofReal (w a / ∑ b, w b) := by
  unfold linearDraw countedDraw
  dsimp only
  rw [ite_eq_left ⟨hw,ht⟩]
  apply (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
  rw [scan_law _ _ hw _ (Finset.nodup_toList _) _ (by rw [Finset.toList_toFinset]) a,
    ← ENNReal.ofReal_mul (div_nonneg (hw a) ht.le),div_mul_cancel₀ _ ht.ne']
  simp

theorem linearDraw_default (p : Kernel Sym) (w : Sym → ℝ)
    (h : ¬ ((∀ a, 0 ≤ w a) ∧ 0 < ∑ a, w a)) (a : Sym) :
    linearDraw p w a = ENNReal.ofReal (p.prob 0 Fin.elim0 a) := by
  unfold linearDraw countedDraw
  dsimp only
  rw [ite_eq_right h]
  simpa using scan_law (anchor p) (p.prob 0 Fin.elim0) (p.nonneg 0 Fin.elim0)
    Finset.univ.toList (Finset.nodup_toList _) 1
    (by rw [Finset.toList_toFinset,p.total]) a

#print axioms countedDraw_bound
#print axioms linearDraw_apply
#print axioms linearDraw_default
end
end NFALM.Analysis
