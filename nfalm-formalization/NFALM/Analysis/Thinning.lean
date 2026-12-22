import NFALM.Analysis.Amplification

/-! Joint inclusion probabilities of the actual Bernoulli thinning primitive. -/
namespace NFALM.Analysis
open scoped ENNReal
variable {α : Type} [DecidableEq α]

theorem reduce_zero (S : Finset α) (p : α → ℝ) {T : Finset α} (h : ¬ T ⊆ S) :
    reduceLaw S p T = 0 := by
  change (if T ⊆ S then (∏ a ∈ T, inclProb (p a)) * ∏ a ∈ S \ T, (1 - inclProb (p a)) else 0) = 0
  exact ite_eq_right h

theorem reduce_support (S : Finset α) (p : α → ℝ) {T : Finset α}
    (ht : T ∈ (reduceLaw S p).support) : T ⊆ S := by
  by_contra h
  exact (PMF.mem_support_iff _ _).mp ht (reduce_zero S p h)

/-- Forcing all atoms in F to survive sets the discard weight to zero on F. -/
theorem reduce_joint (S : Finset α) (p : α → ℝ) (F : Finset α) (hf : F ⊆ S) :
    (reduceLaw S p).toOuterMeasure {T | F ⊆ T} = ∏ a ∈ F, inclProb (p a) := by
  let q := fun a => inclProb (p a)
  let d := fun a => if a ∈ F then (0 : ℝ≥0∞) else 1 - q a
  rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := S.powerset)]
  · calc
      _ = ∑ T ∈ S.powerset, (∏ a ∈ T, q a) * ∏ a ∈ S \ T, d a := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have ht := Finset.mem_powerset.mp hT
        by_cases h : F ⊆ T
        · rw [Set.indicator_of_mem (show T ∈ {T | F ⊆ T} from h)]
          change (if T ⊆ S then (∏ a ∈ T, q a) * ∏ a ∈ S \ T, (1 - q a) else 0) = _
          rw [ite_eq_left ht]
          congr 1
          exact Finset.prod_congr rfl fun a ha => by
            have hnot : a ∉ F := fun hmem => (Finset.mem_sdiff.mp ha).2 (h hmem)
            simp [d, hnot]
        · rw [Set.indicator_of_notMem (show T ∉ {T | F ⊆ T} from h)]
          obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp h
          rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hf ha, hna⟩) (by simp [d, ha]), mul_zero]
      _ = ∏ a ∈ S, (q a + d a) := (Finset.prod_add _ _ _).symm
      _ = ∏ a ∈ F, q a := by
        rw [← Finset.prod_sdiff hf]
        have h1 : (∏ a ∈ S \ F, (q a + d a)) = 1 := by
          refine Finset.prod_eq_one fun a ha => ?_
          have hle : q a ≤ 1 := ENNReal.ofReal_le_one.mpr (min_le_right _ _)
          simp [d, (Finset.mem_sdiff.mp ha).2, add_tsub_cancel_of_le hle]
        rw [h1, one_mul]
        exact Finset.prod_congr rfl fun a ha => by simp [d, ha]
  · intro T ht
    have h : ¬ T ⊆ S := fun h => ht (Finset.mem_powerset.mpr h)
    by_cases he : F ⊆ T <;> simp [Set.indicator, he, reduce_zero S p h]

theorem reduce_single (S : Finset α) (p : α → ℝ) (a : α) (ha : a ∈ S)
    (hp : p a ≤ 1) :
    (reduceLaw S p).toOuterMeasure {T | a ∈ T} = ENNReal.ofReal (p a) := by
  simpa [inclProb, min_eq_left (ENNReal.ofReal_le_one.mpr hp)] using
    reduce_joint S p {a} (Finset.singleton_subset_iff.mpr ha)

theorem reduce_pair (S : Finset α) (p : α → ℝ) (a b : α) (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ b) (hpa : p a ≤ 1) (hpb : p b ≤ 1) :
    (reduceLaw S p).toOuterMeasure {T | a ∈ T ∧ b ∈ T} =
      ENNReal.ofReal (p a) * ENNReal.ofReal (p b) := by
  have iffsub (T : Finset α) : ({a,b} : Finset α) ⊆ T ↔ a ∈ T ∧ b ∈ T := by
    simp [Finset.subset_iff, or_imp, forall_and]
  have hsub := (iffsub S).mpr ⟨ha, hb⟩
  simpa [inclProb, hne, iffsub, min_eq_left (ENNReal.ofReal_le_one.mpr hpa), min_eq_left (ENNReal.ofReal_le_one.mpr hpb)] using reduce_joint S p {a,b} hsub

/-- A normalized indicator transfers unchanged in expectation under thinning
from an old inclusion weight to a smaller, positive new weight. -/
theorem transfer_one (S : Finset α) (p : α → ℝ) (a : α) (ha : a ∈ S)
    {u v : ℝ} (hv : 0 < v) (hle : v ≤ u) (hp : p a = v/u) :
    ex (reduceLaw S p) (fun T => if a ∈ T then ENNReal.ofReal v⁻¹ else 0) =
      ENNReal.ofReal u⁻¹ := by
  have hu := hv.trans_le hle
  have hprob := reduce_single S p a ha (hp ▸ div_le_one_of_le₀ hle hu.le)
  have hmul : v/u * v⁻¹ = u⁻¹ := by field_simp
  calc
    _ = (reduceLaw S p).toOuterMeasure {T | a ∈ T} * ENNReal.ofReal v⁻¹ := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun T => ?_
      by_cases ht : a ∈ T <;> simp [Set.indicator, ht]
    _ = _ := by rw [hprob, hp, ← ENNReal.ofReal_mul (by positivity), hmul]

#print axioms transfer_one
#print axioms reduce_pair
end NFALM.Analysis
