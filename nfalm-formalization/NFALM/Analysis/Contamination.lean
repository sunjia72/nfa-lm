import NFALM.Analysis.StateEstimates
import NFALM.Analysis.Amplification
import NFALM.Analysis.StoppedTV

namespace NFALM.Analysis
open Program
open scoped ENNReal Classical

/-- At least 9/16 good samples (strict) suffice, even if every other sample
is chosen adversarially. Apply the interval-majority lemma at the RMS scale. -/
theorem median_contamination {N : ℕ} (G : Finset (Fin N)) (hg : 9*N < 16*G.card)
    (z : Fin N → ℝ) (a : ℝ) :
    (N : ℝ) * (median (List.ofFn z) - a)^2 ≤ 16 * ∑ j ∈ G, (z j - a)^2 := by
  let S := ∑ j ∈ G, (z j - a)^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 < N := by have := Finset.card_le_univ G; simp at this; omega
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let R := Real.sqrt (16*S/N)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have he : (N : ℝ) * R^2 = 16 * S := by
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  let P := fun j => a-R ≤ z j ∧ z j ≤ a+R
  let B := G.filter fun j => ¬ P j
  have hb : 16 * B.card ≤ N := by
    by_contra! hc
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hsum : (B.card : ℝ) * R^2 < S := by
      calc
        _ = ∑ _ ∈ B, R^2 := by simp
        _ < ∑ j ∈ B, (z j - a)^2 := by
          refine Finset.sum_lt_sum_of_nonempty hne fun j hj => ?_
          have h := (Finset.mem_filter.mp hj).2
          unfold P at h
          by_cases hl : a-R ≤ z j
          · have hu := lt_of_not_ge (fun hu => h ⟨hl, hu⟩)
            exact pow_lt_pow_left₀ (by linarith : R < z j - a) hr (by decide)
          · rw [← neg_sq (z j - a)]
            exact pow_lt_pow_left₀ (by linarith : R < -(z j - a)) hr (by decide)
        _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hcast : (N : ℝ) < 16 * B.card := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hcast.le (sq_nonneg R)]
  have hm : a-R ≤ median (List.ofFn z) ∧ median (List.ofFn z) ≤ a+R := by
    apply median_mem_of_majority
    rw [List.length_ofFn, countP_ofFn_eq_card N z (fun x => a-R ≤ x ∧ x ≤ a+R)]
    have hpart : (G.filter P).card + B.card = G.card := Finset.card_filter_add_card_filter_not P
    have hle : (G.filter P).card ≤ (Finset.univ.filter P).card :=
      Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    change N < 2 * (Finset.univ.filter P).card
    omega
  have hsq : (median (List.ofFn z) - a)^2 ≤ R^2 := by
    rw [← sq_abs (median (List.ofFn z) - a)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩) _
  exact (mul_le_mul_of_nonneg_left hsq hn'.le).trans_eq he

/-- Exponential moment bound at the 7/16 threshold used for integrated error. -/
theorem contaminated_tail {α : Type} (p : PMF α) (B : Set α)
    (hb : p.toOuterMeasure B ≤ ENNReal.ofReal (3/16)) {δ : ℝ} (hd : 0 < δ)
    (N : ℕ) (hn : 8 * Real.log (1 / δ) ≤ N) :
    (ofFnM N fun _ => p).toOuterMeasure
      {v | 7*N ≤ 16 * (Finset.univ.filter fun j => v j ∈ B).card} ≤ ENNReal.ofReal δ := by
  let c : ℝ := 25/14
  have hc : 1 ≤ c := by unfold c; norm_num
  have hpos : 0 < c := by linarith
  have hpow (k : ℕ) (hk : 7*N ≤ 16*k) : c^N ≤ (4:ℝ)^k := by
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul c, Nat.mul_comm N, pow_mul c, ← pow_mul (4:ℝ), Nat.mul_comm k]
    calc
      _ ≤ ((4:ℝ)^7)^N := pow_le_pow_left₀ (by positivity) (by unfold c; norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hk
  have he : (25/16 : ℝ)^N ≤ δ*c^N := by
    have hl : (7/8 : ℝ)^N ≤ δ := by
      refine (pow_le_pow_left₀ (by norm_num) (show (7/8 : ℝ) ≤ Real.exp (-1/8) by
        linarith [Real.add_one_le_exp (-1/8)]) N).trans ?_
      rw [← Real.exp_nat_mul, ← Real.exp_log hd]
      rw [one_div, Real.log_inv] at hn
      exact Real.exp_le_exp.mpr (by linarith)
    rw [show (25/16 : ℝ) = 7/8*c by unfold c; norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  apply (ENNReal.mul_le_mul_iff_left (show ENNReal.ofReal (c^N) ≠ 0 by positivity)
    ENNReal.ofReal_ne_top).mp
  refine (markov_ex _ _ _ (fun v => ∏ j, (if v j ∈ B then (4 : ℝ≥0∞) else 1)) ?_).trans ?_
  · intro v hv
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (hpow _ hv)
  · rw [ex_ofFnM_prod N (fun _ => p) (fun _ a => if a ∈ B then (4 : ℝ≥0∞) else 1)]
    simp only [ex_weight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_mul hd.le]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
    rw [ENNReal.ofReal_pow (by norm_num)]
    apply pow_le_pow_left₀ zero_le
    rw [show (25/16 : ℝ) = 1 + 3 * (3/16) by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr

variable {α : Type} [Fintype α]
abbrev Ratios (α : Type) := (k : ℕ) → (Fin k → α) → α → ℝ

noncomputable def ratioMedian {N : ℕ} (R : Fin N → Ratios α) : Ratios α :=
  fun k x a => median (List.ofFn fun j => R j k x a)

/-- The pointwise median argument summed under the exact prefix law. -/
theorem integrated_median (p : Kernel α) (n : ℕ) {N : ℕ} (G : Finset (Fin N))
    (hg : 9*N < 16*G.card) (R : Fin N → Ratios α) (κ : ℝ)
    (h : ∀ j ∈ G, integrated p (R j) (fun t => t^2) n ≤ 2*n*κ^2) :
    integrated p (ratioMedian R) (fun t => t^2) n ≤ 32*n*κ^2 := by
  have hcard : G.card ≤ N := by simpa using Finset.card_le_univ G
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ 16 * ∑ j ∈ G, integrated p (R j) (fun t => t^2) n := by
      unfold integrated
      rw [Finset.mul_sum, Finset.sum_comm (s := G), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.mul_sum, Finset.sum_comm (s := G), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.mul_sum, mul_left_comm, mul_left_comm (16:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (p.law_nonneg k x)
      rw [Finset.mul_sum, Finset.sum_comm (s := G), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.mul_sum, mul_left_comm, mul_left_comm (16:ℝ)]
      exact mul_le_mul_of_nonneg_left (median_contamination G hg (fun j => R j k x a) 1) (p.nonneg k x a)
    _ ≤ 16 * ∑ _j ∈ G, 2*(n:ℝ)*κ^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcast : (G.card : ℝ) ≤ N := by exact_mod_cast hcard
      nlinarith [mul_le_mul_of_nonneg_right hcast (show 0 ≤ (n:ℝ)*κ^2 by positivity)]

#print axioms integrated_median
#print axioms contaminated_tail

/-- Distribution preservation from the single-core integrated guarantee
(Lemma 3) and the normalized-score relation before first fallback (Lemma 5).
The outer probability is over independent copies of the full random core,
including the prefix-indexed coins. -/
theorem distribution_of_core_bound {Ω : Type} (P : PMF Ω) (p : Kernel α)
    (n N : ℕ) {ε δ : ℝ} (he : 0 < ε) (hd : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 8 * Real.log (1 / δ) ≤ N)
    (R : Ω → Ratios α) (q : (Fin N → Ω) → Kernel α)
    (Z : (Fin N → Ω) → (k : ℕ) → (Fin k → α) → ℝ)
    (hb : P.toOuterMeasure {ω | 2*n*(ε/(6+ε))^2 < integrated p (R ω) (fun t => t^2) n}
      ≤ ENNReal.ofReal (3 / 16))
    (hr : ∀ v ∈ (ofFnM N fun _ => P).support, ∀ k < n, ∀ x, alive (Z v) k x → 0 < p.law k x →
      ∀ a, (q v).prob k x a * Z v k x = p.prob k x a * ratioMedian (R ∘ v) k x a) :
    ENNReal.ofReal (1-δ) ≤ (ofFnM N fun _ => P).toOuterMeasure
      {v | tv ((q v).law n) (p.law n) ≤ n*ε} := by
  let B := {ω | 2*n*(ε/(6+ε))^2 < integrated p (R ω) (fun t => t^2) n}
  let S : Set (Fin N → Ω) := {v | 7*N ≤ 16 * (Finset.univ.filter fun j => v j ∈ B).card}
  let μ := ofFnM N fun _ => P
  have hs : μ.toOuterMeasure S ≤ ENNReal.ofReal δ := contaminated_tail P B hb hd.1 N hn
  refine le_trans ?_ (pmf_mono_support μ (S := Sᶜ) ?_)
  · have hc := toOuterMeasure_add_compl μ S
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
    rw [ENNReal.eq_sub_of_add_eq hf ((add_comm _ _).trans hc),
      ENNReal.ofReal_sub _ hd.1.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hs 1
  · intro v hvs hv
    apply tv_of_integrated p (q v) (Z v) (ratioMedian (R ∘ v)) n he (hr v hvs)
    let G := Finset.univ.filter fun j => v j ∉ B
    have hg : 9*N < 16*G.card := by
      have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => v j ∈ B)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      change ¬ 7*N ≤ 16 * (Finset.univ.filter fun j => v j ∈ B).card at hv
      unfold G
      omega
    exact integrated_median p n G hg (R ∘ v) _ (fun j hj => le_of_not_gt (Finset.mem_filter.mp hj).2)

#print axioms distribution_of_core_bound
end NFALM.Analysis
