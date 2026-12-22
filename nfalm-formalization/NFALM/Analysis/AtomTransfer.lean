import NFALM.Analysis.Thinning
import NFALM.Analysis.Oracle

namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section

variable {α : Type} [DecidableEq α]

def normalizedHit (T : Finset α) (a : α) (u : ℝ) : ℝ≥0∞ :=
  if a ∈ T then ENNReal.ofReal u⁻¹ else 0

theorem normalized_prod (F T : Finset α) (u : α → ℝ) :
    (∏ a ∈ F, normalizedHit T a (u a)) =
      if F ⊆ T then ∏ a ∈ F, ENNReal.ofReal (u a)⁻¹ else 0 := by
  split
  next h => exact Finset.prod_congr rfl fun a ha => ite_eq_left (h ha)
  next h =>
    obtain ⟨a,ha,ht⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero ha (ite_eq_right ht)

/-- Distinct candidate copies are indexed before projection to children.
Thus two copies may refer to the same child, giving a square on the right. -/
theorem transfer_distinct (S F : Finset α) (p u v : α → ℝ)
    (hp : ∀ a ∈ F, a ∈ S → 0 < v a ∧ v a ≤ u a ∧ p a = v a / u a) :
    ex (reduceLaw S p) (fun T => ∏ a ∈ F, normalizedHit T a (v a)) =
      ∏ a ∈ F, normalizedHit S a (u a) := by
  by_cases hs : F ⊆ S
  · have he : ex (reduceLaw S p) (fun T => ∏ a ∈ F, normalizedHit T a (v a)) =
        (reduceLaw S p).toOuterMeasure {T | F ⊆ T} * ∏ a ∈ F, ENNReal.ofReal (v a)⁻¹ := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun T => by
        by_cases ht : F ⊆ T <;> simp [normalized_prod, Set.indicator, ht]
    rw [he, reduce_joint S p F hs, normalized_prod, ite_eq_left hs, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    obtain ⟨hv,hle,heq⟩ := hp a ha (hs ha)
    have hu := hv.trans_le hle
    have hl := div_le_one_of_le₀ hle hu.le
    rw [inclProb, heq, min_eq_left hl, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · rw [normalized_prod F S, ite_eq_right hs]
    unfold ex
    apply ENNReal.tsum_eq_zero.mpr
    intro T
    dsimp only
    by_cases ht : T ⊆ S
    · rw [normalized_prod, ite_eq_right (fun h => hs (h.trans ht)), mul_zero]
    · rw [reduce_zero S p ht, zero_mul]

theorem row_product {β : Type} (k : ℕ) (f : ℕ → PMF β) (d : β)
    (g : Fin k → β → ℝ≥0∞) :
    ex ((List.range k).mapM f) (fun T => ∏ i : Fin k, g i (T.getD i.val d)) =
      ∏ i : Fin k, ex (f i.val) (g i) := by
  have he : List.range k = List.ofFn (fun i : Fin k => i.val) := by
    apply List.ext_getElem <;> simp
  rw [he, mapM_ofFn_pmf, ex_map, ← ex_ofFnM_prod k (fun i => f i.val) g]
  congr 1
  funext v
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [List.getD, i.isLt]

variable {Sym : Type} [DecidableEq Sym] {h : ℕ}

/-- Conditional on the entire expansion, the final rate may depend on
every row. The normalized products transfer for any such rate. -/
theorem finish_product (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) (p : ℝ)
    (hp : 0 < p) (hle : p ≤ ρ) (F : Fin (par.ns * par.nt) → Finset (Atom Sym h))
    (w : Atom Sym h → ℝ) (hw : ∀ i, ∀ a ∈ F i, 0 < w a) :
    ex (finishNode par ρ T p) (fun s =>
      ∏ i, ∏ a ∈ F i, normalizedHit (s.S i.val) a (p * w a)) =
      ∏ i, ∏ a ∈ F i, normalizedHit (T.getD i.val ∅) a (ρ * w a) := by
  unfold finishNode
  simp only [pmf_bind_eq, pmf_pure_eq, ex_bind, ex_pure]
  rw [row_product _ _ ∅ (fun i R => ∏ a ∈ F i, normalizedHit R a (p * w a))]
  refine Finset.prod_congr rfl fun i _ => ?_
  apply transfer_distinct (T.getD i.val ∅) (F i) (fun _ => p/ρ)
    (fun a => ρ * w a) (fun a => p * w a)
  intro a ha _
  have hw' := hw i a ha
  exact ⟨mul_pos hp hw', mul_le_mul_of_nonneg_right hle hw'.le,
    (mul_div_mul_right _ _ hw'.ne').symm⟩

/-- Transfer through an arbitrary canonical projection. The indexing set
can retain the parent prefix when the child map forgets it. -/
theorem project_transfer {β ι : Type} [DecidableEq β] (S : Finset α) (p : α → ℝ)
    (project : Finset α → Finset β) (F : Finset ι) (copy : ι → α) (out : ι → β)
    (hinj : Set.InjOn copy F) (u v : α → ℝ)
    (hmem : ∀ T ⊆ S, ∀ i ∈ F, out i ∈ project T ↔ copy i ∈ T)
    (hp : ∀ i ∈ F, copy i ∈ S → 0 < v (copy i) ∧ v (copy i) ≤ u (copy i) ∧
      p (copy i) = v (copy i) / u (copy i)) :
    ex (reduceLaw S p) (fun T => ∏ i ∈ F, normalizedHit (project T) (out i) (v (copy i))) =
      ∏ i ∈ F, normalizedHit S (copy i) (u (copy i)) := by
  have he := transfer_distinct S (F.image copy) p u v (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hp i hi)
  simp only [Finset.prod_image hinj] at he
  refine Eq.trans (ex_support_congr _ ?_) he
  intro T ht
  have hs : T ⊆ S := by
    by_contra hn
    exact (PMF.mem_support_iff _ _).mp ht (reduce_zero S p hn)
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [normalizedHit, hmem T hs i hi]

#print axioms transfer_distinct
#print axioms finish_product
#print axioms project_transfer
end
end NFALM.Analysis
