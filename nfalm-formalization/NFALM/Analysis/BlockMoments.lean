import NFALM.Analysis.Amplification
import NFALM.Analysis.BlockTail

/-! From the mixed second moments to concentration of the lower median. -/
namespace NFALM.Analysis
open Program MeasureTheory
open scoped ENNReal

theorem block_variance_le {κ W : ℝ} {n s : ℕ} (hk : 0 < κ) (hk' : κ ≤ 1/2)
    (hw : 0 < W) (hs : 16 * ((n : ℝ) + 1) / (κ^2 * (1-κ)) ≤ s) :
    ((n : ℝ) + 1) * W^2 / ((1-κ) * s) ≤ (1/6) * (κ*W/(1+κ))^2 := by
  have h1 : 0 < 1 - κ := by linarith
  have hs' : 0 < (s : ℝ) := lt_of_lt_of_le (by positivity) hs
  have hm := (div_le_iff₀ (by positivity : 0 < κ^2 * (1-κ))).mp hs
  have hu : 6 * (1+κ)^2 ≤ 16 := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n : ℝ) + 1)]

theorem block_deviation {κ W z : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/2) (hw : 0 < W)
    (hz : ¬ (W / (1+κ) ≤ z ∧ z ≤ W / (1-κ))) :
    (κ*W/(1+κ))^2 ≤ (z-W)^2 := by
  have h1 : 0 < 1 - κ := by linarith
  have h2 : 0 < 1 + κ := by positivity
  have he : κ*W/(1+κ) = W - W/(1+κ) := by field_simp; ring
  have hd : 0 ≤ κ*W/(1+κ) := by positivity
  by_cases hl : W / (1+κ) ≤ z
  · have hh := lt_of_not_ge (fun h => hz ⟨hl,h⟩)
    have h3 : κ*W/(1+κ) ≤ κ*W/(1-κ) :=
      div_le_div_of_nonneg_left (by positivity) h1 (by linarith)
    have he' : κ*W/(1-κ) = W/(1-κ) - W := by field_simp; ring
    exact pow_le_pow_left₀ hd (by linarith) _
  · rw [← neg_sq (z-W)]
    exact pow_le_pow_left₀ hd (by linarith) _

noncomputable def badBlocks {B : ℕ} (κ W : ℝ) (z : Fin B → ℝ) : Finset (Fin B) :=
  Finset.univ.filter fun t => ¬ (W/(1+κ) ≤ z t ∧ z t ≤ W/(1-κ))

theorem badBlocks_intersection {Ω : Type} (p : PMF Ω) {B n s : ℕ}
    (z : Ω → Fin B → ℝ) {κ W : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/2) (hw : 0 < W)
    (hs : 16 * ((n : ℝ) + 1) / (κ^2 * (1-κ)) ≤ s)
    (hm : ∀ F : Finset (Fin B),
      ex p (fun ω => ∏ t ∈ F, ENNReal.ofReal ((z ω t - W)^2)) ≤
        ENNReal.ofReal (((n : ℝ) + 1) * W^2 / ((1-κ) * s)) ^ F.card)
    (F : Finset (Fin B)) :
    p.toOuterMeasure {ω | F ⊆ badBlocks κ W (z ω)} ≤ ENNReal.ofReal ((1/6 : ℝ)^F.card) := by
  let c := ENNReal.ofReal ((κ*W/(1+κ))^2)
  have hc : c ≠ 0 := by unfold c; positivity
  apply (ENNReal.mul_le_mul_iff_left (pow_ne_zero F.card hc)
    (ENNReal.pow_ne_top (by unfold c; finiteness))).mp
  refine (markov_ex _ _ _ (fun ω => ∏ t ∈ F, ENNReal.ofReal ((z ω t - W)^2)) ?_).trans
    ((hm F).trans ?_)
  · intro ω hω
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun t ht => ENNReal.ofReal_le_ofReal
      (block_deviation hk hk' hw (Finset.mem_filter.mp (hω ht)).2)
  · rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow]
    refine pow_le_pow_left₀ zero_le ?_ _
    unfold c
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (block_variance_le hk hk' hw hs)

theorem median_bad_subset {B : ℕ} (κ W : ℝ) (z : Fin B → ℝ)
    (h : ¬ (W/(1+κ) ≤ median (List.ofFn z) ∧ median (List.ofFn z) ≤ W/(1-κ))) :
    B ≤ 2 * (badBlocks κ W z).card := by
  by_contra! hsmall
  apply h
  apply median_mem_of_majority
  rw [List.length_ofFn, countP_ofFn_eq_card B z (fun x => W/(1+κ) ≤ x ∧ x ≤ W/(1-κ))]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun t : Fin B => W/(1+κ) ≤ z t ∧ z t ≤ W/(1-κ))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  unfold badBlocks at hsmall
  omega

/-- Per-state concentration with exactly the main-text parameters, assuming
the mixed moment bound of the weighted block intersection lemma. -/
theorem median_tail_of_moments {Ω : Type} (p : PMF Ω) (n h m : ℕ)
    (ε δ W : ℝ) (he : ε ∈ Set.Ioo (0 : ℝ) 1) (hw : 0 < W) (hd : 0 < h * m)
    (z : Ω → Fin (params Real.log ε δ n h m).nt → ℝ)
    (hm : ∀ F : Finset (Fin (params Real.log ε δ n h m).nt),
      ex p (fun ω => ∏ t ∈ F, ENNReal.ofReal ((z ω t - W)^2)) ≤
        ENNReal.ofReal (((n : ℝ) + 1) * W^2 /
          ((1-ε/(6+ε)) * (params Real.log ε δ n h m).ns)) ^ F.card) :
    p.toOuterMeasure {ω | ¬ (W/(1+ε/(6+ε)) ≤ median (List.ofFn (z ω)) ∧
        median (List.ofFn (z ω)) ≤ W/(1-ε/(6+ε)))} ≤
      ENNReal.ofReal (1 / (16 * ((h*m : ℕ) : ℝ))) := by
  have he0 := he.1
  have he1 := he.2
  have hk : 0 < ε/(6+ε) := by positivity
  have hk' : ε/(6+ε) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs : 16 * ((n : ℝ) + 1) / ((ε/(6+ε))^2 * (1-ε/(6+ε))) ≤
      ((params Real.log ε δ n h m).ns : ℝ) := Nat.le_ceil _
  have hb : 8 * Real.log (16 * ((h*m : ℕ) : ℝ)) ≤
      ((params Real.log ε δ n h m).nt : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact Nat.le_ceil _
  have hd' : 0 < ((h*m : ℕ) : ℝ) := by exact_mod_cast hd
  refine (measure_mono (μ := p.toOuterMeasure) ?_).trans
    ((intersection_tail p.toOuterMeasure (fun ω => badBlocks (ε/(6+ε)) W (z ω))
      (badBlocks_intersection p z hk hk' hw hs hm)).trans
      (ENNReal.ofReal_le_ofReal (block_tail_rounding (by positivity) hb)))
  exact fun ω hω => median_bad_subset _ _ _ hω

#print axioms median_tail_of_moments
end NFALM.Analysis
