import NFALM.Analysis.LayerBudget

/-! Intersection-tail bound used in the proof of the state and query estimates.
No block independence is needed. We round 1/6 up to (7/16)^2, avoiding
fractional powers when the number of blocks is odd. -/
namespace NFALM.Analysis
open MeasureTheory

theorem intersection_tail {Ω : Type} (μ : OuterMeasure Ω) {B : ℕ}
    (bad : Ω → Finset (Fin B))
    (hb : ∀ F : Finset (Fin B), μ {ω | F ⊆ bad ω} ≤ ENNReal.ofReal ((1 / 6 : ℝ) ^ F.card)) :
    μ {ω | B ≤ 2 * (bad ω).card} ≤ ENNReal.ofReal ((7 / 8 : ℝ) ^ B) := by
  classical
  let I := (Finset.univ : Finset (Fin B)).powerset
  let E : Finset (Fin B) → Set Ω := fun F => {ω | B ≤ 2 * F.card ∧ F ⊆ bad ω}
  have hsub : {ω | B ≤ 2 * (bad ω).card} ⊆ ⋃ F ∈ I, E F := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨bad ω, Set.mem_iUnion.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hω, Finset.Subset.refl _⟩⟩
  have he (F : Finset (Fin B)) (_ : F ∈ I) :
      μ (E F) ≤ ENNReal.ofReal ((7 / 16 : ℝ) ^ B) := by
    by_cases hf : B ≤ 2 * F.card
    · refine (measure_mono (μ := μ) (t := {ω | F ⊆ bad ω}) (fun _ h => h.2)).trans
        ((hb F).trans (ENNReal.ofReal_le_ofReal ?_))
      calc
        (1 / 6 : ℝ) ^ F.card ≤ ((7 / 16 : ℝ)^2) ^ F.card :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (7 / 16 : ℝ) ^ (2 * F.card) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hf
    · simp [E, hf]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le I E).trans
    ((Finset.sum_le_sum he).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  have hi : I.card = 2 ^ B := by simp [I]
  rw [hi, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

theorem block_tail_rounding {D : ℝ} (hd : 0 < D) {B : ℕ} (hb : 8 * Real.log D ≤ B) :
    (7 / 8 : ℝ) ^ B ≤ 1 / D := by
  have h : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
    linarith [Real.add_one_le_exp (-1 / 8)]
  refine (pow_le_pow_left₀ (by norm_num) h B).trans ?_
  rw [← Real.exp_nat_mul, one_div, ← Real.exp_log hd, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith)

theorem query_block_tail {Ω : Type} (μ : OuterMeasure Ω)
    {Sym Q : Type} [Fintype Sym] [LinearOrder Q] (A : Constraint Sym Q)
    (n h B : ℕ) (hk : 0 < h * Program.cardQu A n)
    (hb : 8 * Real.log (16 * ((h * Program.cardQu A n : ℕ) : ℝ)) ≤ B)
    (bad : ℕ × Fin h → Ω → Finset (Fin B))
    (hbad : ∀ i ∈ (queryLayers A n) ×ˢ (Finset.univ : Finset (Fin h)),
      ∀ F : Finset (Fin B), μ {ω | F ⊆ bad i ω} ≤ ENNReal.ofReal ((1 / 6 : ℝ) ^ F.card)) :
    μ (⋃ i ∈ (queryLayers A n) ×ˢ (Finset.univ : Finset (Fin h)),
       {ω | B ≤ 2 * (bad i ω).card}) ≤ ENNReal.ofReal (1 / 16) := by
  apply query_union_le μ A n h
  intro i hi
  have hpos : 0 < ((h * Program.cardQu A n : ℕ) : ℝ) := by exact_mod_cast hk
  exact (intersection_tail μ (bad i) (hbad i hi)).trans
    (ENNReal.ofReal_le_ofReal (block_tail_rounding (by positivity) hb))

end NFALM.Analysis
