import NFALM.Analysis.RowBound

namespace NFALM.Analysis
open scoped ENNReal Classical
noncomputable section

variable {Ω ι : Type}

/-- Recenter a second-moment estimate without taking the difference of
two potentially infinite expectations. -/
theorem center_le (P : PMF Ω) (X : Ω → ℝ) (μ c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ t, 0 ≤ X t) (hm : 0 ≤ μ)
    (h₁ : ex P (fun t => ENNReal.ofReal (X t)) = ENNReal.ofReal μ)
    (D : ℝ≥0∞)
    (h₂ : ex P (fun t => ENNReal.ofReal ((X t)^2)) ≤ ENNReal.ofReal (μ^2) + D) :
    ex P (fun t => ENNReal.ofReal ((X t - c)^2)) ≤ ENNReal.ofReal ((μ-c)^2) + D := by
  have eq (x : ℝ) (h : 0 ≤ x) :
      ENNReal.ofReal ((x-c)^2) + ENNReal.ofReal (2*c) * ENNReal.ofReal x =
      ENNReal.ofReal (x^2) + ENNReal.ofReal (c^2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (2*c) * ENNReal.ofReal μ)
    (by finiteness)).mp
  rw [add_right_comm _ D, eq μ hm]
  conv_lhs => rw [← h₁, ← ex_const_mul, ← ex_add]
  simp_rw [fun t => eq (X t) (hx t)]
  rw [ex_add, ex_constant, add_right_comm]
  exact add_le_add_left h₂ _

/-- Each off-diagonal pair transfers exactly. Only the diagonal costs
an additional term, even when the old variables coincide. -/
theorem square_sum_le (P : PMF Ω) (I : Finset ι) (X : ι → Ω → ℝ≥0∞)
    (μ D : ι → ℝ≥0∞)
    (hdiag : ∀ i ∈ I, ex P (fun t => X i t * X i t) ≤ μ i * μ i + D i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ex P (fun t => X i t * X j t) = μ i * μ j) :
    ex P (fun t => (∑ i ∈ I, X i t)^2) ≤ (∑ i ∈ I, μ i)^2 + ∑ i ∈ I, D i := by
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [ex_sum_finite P I (fun i t => ∑ j ∈ I, X i t * X j t), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [ex_sum_finite P I (fun j t => X i t * X j t)]
  calc
    _ ≤ ∑ j ∈ I, (μ i * μ j + if i = j then D i else 0) := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases he : i = j
      · subst j; simpa using hdiag i hi
      · simp [hpair i hi j hj he,he]
    _ = _ := by simp [Finset.sum_add_distrib,hi]

/-- Weighting by a deterministic coefficient preserves the cross terms.
The upper bound on each normalized indicator controls its square. -/
theorem weighted_square (P : PMF Ω) (I : Finset ι) (X : ι → Ω → ℝ≥0∞)
    (μ C w : ι → ℝ≥0∞)
    (hmean : ∀ i ∈ I, ex P (X i) = μ i)
    (hcap : ∀ i ∈ I, ∀ t ∈ P.support, X i t ≤ C i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ex P (fun t => X i t * X j t) = μ i * μ j) :
    ex P (fun t => (∑ i ∈ I, w i * X i t)^2) ≤
      (∑ i ∈ I, w i * μ i)^2 + ∑ i ∈ I, w i ^ 2 * C i * μ i := by
  apply square_sum_le P I (fun i t => w i * X i t) (fun i => w i * μ i)
    (fun i => w i ^ 2 * C i * μ i)
  · intro i hi
    refine le_trans ?_ le_add_self
    rw [← hmean i hi, ← ex_const_mul]
    apply ex_le_support
    intro t ht
    calc
      _ = w i ^ 2 * X i t * X i t := by ring
      _ ≤ _ := by gcongr; exact hcap i hi t ht
  · intro i hi j hj hn
    simp_rw [mul_mul_mul_comm (w i) _ (w j),ex_const_mul,hpair i hi j hj hn]

/-- Centered deviations of a weighted sum, with all coefficients in the
nonnegative reals and its variance budget in the extended reals. -/
theorem weighted_center (P : PMF Ω) (I : Finset ι) (X : ι → Ω → ℝ)
    (μ w : ι → ℝ) (C : ι → ℝ≥0∞) (c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ i ∈ I, ∀ t, 0 ≤ X i t) (hm : ∀ i ∈ I, 0 ≤ μ i) (hw : ∀ i, 0 ≤ w i)
    (hmean : ∀ i ∈ I, ex P (fun t => ENNReal.ofReal (X i t)) = ENNReal.ofReal (μ i))
    (hcap : ∀ i ∈ I, ∀ t ∈ P.support, ENNReal.ofReal (X i t) ≤ C i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ex P (fun t => ENNReal.ofReal (X i t) * ENNReal.ofReal (X j t)) =
        ENNReal.ofReal (μ i) * ENNReal.ofReal (μ j)) :
    ex P (fun t => ENNReal.ofReal (((∑ i ∈ I, w i * X i t) - c)^2)) ≤
      ENNReal.ofReal (((∑ i ∈ I, w i * μ i) - c)^2) +
      ∑ i ∈ I, ENNReal.ofReal (w i) ^ 2 * C i * ENNReal.ofReal (μ i) := by
  have h1 (t : Ω) (i) (hi : i ∈ I) := mul_nonneg (hw i) (hx i hi t)
  have h2 (i) (hi : i ∈ I) := mul_nonneg (hw i) (hm i hi)
  apply center_le P (fun t => ∑ i ∈ I, w i * X i t) _ c hc
    (fun t => Finset.sum_nonneg (h1 t)) (Finset.sum_nonneg h2)
  · simp_rw [fun t => ENNReal.ofReal_sum_of_nonneg (h1 t), ENNReal.ofReal_sum_of_nonneg h2,
      ENNReal.ofReal_mul (hw _)]
    rw [ex_sum_finite P I (fun i t => ENNReal.ofReal (w i) * ENNReal.ofReal (X i t))]
    exact Finset.sum_congr rfl fun i hi => by rw [ex_const_mul,hmean i hi]
  · simp_rw [fun t => ENNReal.ofReal_pow (Finset.sum_nonneg (h1 t)),
      ENNReal.ofReal_pow (Finset.sum_nonneg h2),fun t => ENNReal.ofReal_sum_of_nonneg (h1 t),
      ENNReal.ofReal_sum_of_nonneg h2,ENNReal.ofReal_mul (hw _)]
    exact weighted_square P I (fun i t => ENNReal.ofReal (X i t))
      (fun i => ENNReal.ofReal (μ i)) C (fun i => ENNReal.ofReal (w i)) hmean hcap hpair

#print axioms weighted_center
end
end NFALM.Analysis
