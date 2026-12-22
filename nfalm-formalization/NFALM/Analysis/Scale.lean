import NFALM.Analysis.Work
namespace NFALM.Analysis
open Program
variable {Sym Q : Type} [Fintype Sym] [Fintype Q] [LinearOrder Q]

theorem log_scale {x : ℝ} (hx : 2 ≤ x) : 1+Real.log x ≤ 3*Real.log x := by
  have h := Real.log_le_log (by norm_num) hx
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

theorem slots_bound (A : Constraint Sym Q) (n h : ℕ) (ε δ : ℝ)
    (hn : 0 < n) (hm : 0 < Fintype.card Q) (hh : 0 < h) (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    slots (params Real.log ε δ n h (cardQu A n)) ≤
      525000*((n:ℝ)/ε^2)*(1+Real.log ((n:ℝ)*Fintype.card Q*h)) := by
  let p := params Real.log ε δ n h (cardQu A n)
  let X : ℝ := (n:ℝ)*Fintype.card Q*h
  have hx : 1 ≤ X := by
    unfold X
    exact_mod_cast (show 1 ≤ n*Fintype.card Q*h from Nat.mul_pos (Nat.mul_pos hn hm) hh)
  have hnm : (1:ℝ) ≤ (n:ℝ)*Fintype.card Q := by
    exact_mod_cast (show 1 ≤ n*Fintype.card Q from Nat.mul_pos hn hm)
  have hl := Real.log_nonneg hx
  have hc : 16*(h:ℝ)*(n*(Fintype.card Q:ℝ)+1) ≤ 32*X := by
    unfold X
    nlinarith [mul_le_mul_of_nonneg_left hnm (Nat.cast_nonneg (α := ℝ) h)]
  have ht : (p.nt:ℝ) ≤ 256*(1+Real.log X) := by
    have hm' := Real.log_le_log (by positivity) hc
    rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)] at hm'
    refine (blocks_upper A n h hh ε δ).trans ?_
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he' := he.1
  have hz : 1 ≤ (n:ℝ)/ε^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [he.2]
  have hs : (p.ns:ℝ) ≤ 2049*((n:ℝ)/ε^2) := by
    refine (samples_upper n h _ ε δ he).trans ?_
    have hi := div_le_div_of_nonneg_right hn' (sq_nonneg ε)
    linarith [show 1024*((n:ℝ)+1)/ε^2 = 1024*((n:ℝ)/ε^2+1/ε^2) by ring]
  have h1 := mul_le_mul hs ht (Nat.cast_nonneg _) (by positivity)
  change (p.ns:ℝ)*p.nt+1 ≤ 525000*((n:ℝ)/ε^2)*(1+Real.log X)
  linarith [dim_mono (by positivity : 0 ≤ (n:ℝ)/ε^2) (show 1 ≤ 1+Real.log X by linarith)]

theorem outer_bound (n h c : ℕ) (ε δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1) :
    3+392*((params Real.log ε δ n h c).nu:ℝ) ≤ 3200*(1+Real.log (1/δ)) := by
  have hl := Real.log_nonneg (show 1 ≤ 1/δ from ((one_lt_div hd.1).mpr hd.2).le)
  linarith [repetitions_upper n h c ε δ hd]

end NFALM.Analysis
