import NFALM.Analysis.RowBound
import NFALM.Analysis.Contamination
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section

theorem median_square {N : ℕ} (hn : 0 < N) (z : Fin N → ℝ) (W : ℝ) :
    (median (List.ofFn z) - W)^2 ≤ (2/(N:ℝ)) * ∑ i, (z i - W)^2 := by
  let S := ∑ i, (z i - W)^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let r := Real.sqrt (2/(N:ℝ) * S)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = (2/(N:ℝ)) * S := Real.sq_sqrt (by positivity)
  let P := fun i => W-r ≤ z i ∧ z i ≤ W+r
  let F := Finset.univ.filter fun i => ¬ P i
  have hb : 2 * F.card < N := by
    by_contra! hc
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hu : (F.card:ℝ) * r^2 < S := by
      calc
        _ = ∑ _ ∈ F, r^2 := by simp
        _ < ∑ i ∈ F, (z i-W)^2 := by
          refine Finset.sum_lt_sum_of_nonempty hne fun i hi => ?_
          have h := (Finset.mem_filter.mp hi).2
          unfold P at h
          rw [← sq_abs (z i-W)]
          exact pow_lt_pow_left₀ (lt_of_not_ge fun hle =>
            h ⟨by linarith [(abs_le.mp hle).1],by linarith [(abs_le.mp hle).2]⟩) hr (by decide)
        _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hcast : (N:ℝ) ≤ 2 * F.card := by exact_mod_cast hc
    have hmul : (N:ℝ)*r^2 = 2*S := by rw [he]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hcast (sq_nonneg r)]
  have hm : W-r ≤ median (List.ofFn z) ∧ median (List.ofFn z) ≤ W+r := by
    apply median_mem_of_majority
    rw [List.length_ofFn,countP_ofFn_eq_card N z (fun a => W-r ≤ a ∧ a ≤ W+r)]
    have hpart : (Finset.univ.filter P).card + F.card = N := by
      simpa [F] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    change N < 2 * (Finset.univ.filter P).card
    omega
  rw [← he,← sq_abs (median (List.ofFn z)-W)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hm.1],by linarith [hm.2]⟩) _

theorem witness_mse {Ω : Type} (P : PMF Ω) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < par.nt)
    (hs : 16*((n:ℝ)+1)/(par.kappa^2 * (1-par.kappa)) ≤ par.ns)
    (W : ℝ) (f : Ω → ℝ) (hm : MomentWitness P n par W f) :
    ex P (fun s => ENNReal.ofReal ((f s-W)^2)) ≤ ENNReal.ofReal ((par.kappa^2 / 8)*W^2) := by
  obtain ⟨D,he,hF⟩ := hm
  let v := par.kappa^2 / 16 * W^2
  have hv : 0 ≤ v := by unfold v; positivity
  have h1 := sub_pos.mpr hk.2
  have h0 := hk.1
  have hns : 0 < (par.ns:ℝ) := lt_of_lt_of_le (by positivity) hs
  have ht' : 0 < (par.nt:ℝ) := by exact_mod_cast ht
  have hsingle (i : Fin par.nt) :
      ex D (fun z => ENNReal.ofReal ((z i-W)^2)) ≤ ENNReal.ofReal v := by
    have ht := hF {i}
    simp only [Finset.prod_singleton,Finset.card_singleton,pow_one] at ht
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := (div_le_iff₀ (by positivity)).mp hs
    apply (div_le_iff₀ (by positivity)).mpr
    unfold v
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg W)]
  have he' := congrArg (fun p : PMF ℝ => ex p (fun x => ENNReal.ofReal ((x-W)^2))) he
  simp only [ex_map] at he'
  rw [← he']
  refine le_trans (ex_mono D (g := fun z => ENNReal.ofReal (2/(par.nt:ℝ)) *
    ∑ i, ENNReal.ofReal ((z i-W)^2)) ?_) ?_
  · intro z
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (median_square ht z W)
  · rw [ex_const_mul,ex_sum_finite D Finset.univ (fun i z => ENNReal.ofReal ((z i-W)^2))]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hsingle i)) zero_le).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold v
    field_simp
    <;> ring

def rel (W z : ℝ) := if W = 0 then 1 else z/W

theorem relative_mse {Ω : Type} (P : PMF Ω) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < par.nt)
    (hs : 16*((n:ℝ)+1)/(par.kappa^2 * (1-par.kappa)) ≤ par.ns)
    (W : ℝ) (f : Ω → ℝ) (hm : 0 < W → MomentWitness P n par W f) (hw : 0 ≤ W) :
    ex P (fun s => ENNReal.ofReal ((rel W (f s)-1)^2)) ≤ ENNReal.ofReal (par.kappa^2 / 8) := by
  rcases hw.eq_or_lt with h|h
  · simp [← h,rel]
  have he (x : ℝ) : (rel W x - 1)^2 = (W^2)⁻¹ * (x-W)^2 := by
    rw [rel,ite_eq_right h.ne']
    field_simp
  simp_rw [he,ENNReal.ofReal_mul (by positivity : 0 ≤ (W^2)⁻¹)]
  rw [ex_const_mul]
  refine (mul_le_mul_of_nonneg_left (witness_mse P n par hk ht hs W f (hm h)) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem mixture_square {ι : Type} [Fintype ι] (w r : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ((∑ i, w i * r i) - 1)^2 ≤ ∑ i, w i * (r i - 1)^2 := by
  let m := ∑ i, w i * r i
  have hx : 0 ≤ ∑ i, w i * (r i - m)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have he (i) : w i * (r i - m)^2 =
      w i * (r i - 1)^2 + (2 - 2*m)*(w i * r i) + (m^2-1)*w i := by ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,hs] at hx
  change (m - 1)^2 ≤ _
  change 0 ≤ (∑ i, w i * (r i - 1)^2) + (2 - 2*m)*m + (m^2-1)*1 at hx
  linarith

theorem mixture_mse {Ω ι : Type} [Fintype ι] (P : PMF Ω) (w : ι → ℝ)
    (r : Ω → ι → ℝ) (f : Ω → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ t ∈ P.support, f t = ∑ i, w i * r t i)
    (hb : ∀ i, ex P (fun t => ENNReal.ofReal ((r t i - 1)^2)) ≤ ENNReal.ofReal C) :
    ex P (fun t => ENNReal.ofReal ((f t-1)^2)) ≤ ENNReal.ofReal C := by
  refine le_trans (ex_le_support P (g := fun t =>
    ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal ((r t i - 1)^2)) ?_) ?_
  · intro t ht
    rw [hf t ht]
    refine (ENNReal.ofReal_le_ofReal (mixture_square w (r t) hw hs)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hw i)
  · rw [ex_sum_finite P _ (fun i t => ENNReal.ofReal (w i) * ENNReal.ofReal ((r t i - 1)^2))]
    simp_rw [ex_const_mul]
    refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i)
      (show 0 ≤ ENNReal.ofReal (w i) from zero_le))).trans_eq ?_
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one,one_mul]

#print axioms relative_mse
#print axioms mixture_mse
end
end NFALM.Analysis
