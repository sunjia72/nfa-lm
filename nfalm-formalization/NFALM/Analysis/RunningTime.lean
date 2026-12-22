import NFALM.Model.Run

/-! Explicit size and parameter bounds for the main algorithm.
The additive ones retain the ceiling costs when δ tends to 1 or nmh = 1. -/
namespace NFALM.Analysis
open Program

theorem cardQu_upper {Sym Q : Type} [Fintype Sym] [Fintype Q] [LinearOrder Q]
    (A : Constraint Sym Q) (n : ℕ) :
    cardQu A n ≤ n * Fintype.card Q + 1 := by
  unfold cardQu
  rw [Finset.sum_range_succ]
  have ht : (layer A n n).card = 1 := by simp [layer]
  rw [ht]
  have hi (l : ℕ) (hl : l ∈ Finset.range n) :
      (layer A n l).card ≤ Fintype.card Q := by
    rw [layer, ite_eq_left (Finset.mem_range.mp hl)]
    exact Finset.card_image_le.trans (Finset.card_le_univ _)
  simpa using Nat.add_le_add_right (Finset.sum_le_sum hi) 1

theorem ceiling_log_upper {x : ℝ} (hx : 1 ≤ x) :
    (⌈8*Real.log x⌉₊ : ℝ) ≤ 1 + 8*Real.log x := by
  have h := Real.log_nonneg hx
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 8*Real.log x by positivity)]

theorem repetitions_upper (n h m : ℕ) (ε δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1) :
    ((params Real.log ε δ n h m).nu : ℝ) ≤ 1 + 8 * Real.log (1/δ) := by
  exact ceiling_log_upper ((le_div_iff₀ hd.1).mpr (by simpa using hd.2.le))

theorem blocks_upper {Sym Q : Type} [Fintype Sym] [Fintype Q] [LinearOrder Q]
    (A : Constraint Sym Q) (n h : ℕ) (hh : 0 < h) (ε δ : ℝ) :
    ((params Real.log ε δ n h (cardQu A n)).nt : ℝ) ≤
      1 + 8*Real.log (16 * (h:ℝ) * (n * (Fintype.card Q:ℝ) + 1)) := by
  have hc : 1 ≤ cardQu A n := by
    unfold cardQu
    rw [Finset.sum_range_succ]
    simp [layer]
  have h1 : 1 ≤ 16 * (h:ℝ) * (cardQu A n:ℝ) := by
    have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
    have h2 : (1:ℝ) ≤ cardQu A n := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (cardQu A n : ℝ))]
  refine (ceiling_log_upper h1).trans ?_
  have hbound : (cardQu A n:ℝ) ≤ n * (Fintype.card Q:ℝ) + 1 := by
    exact_mod_cast cardQu_upper A n
  gcongr

theorem samples_upper (n h m : ℕ) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    ((params Real.log ε δ n h m).ns : ℝ) ≤ 1 + 1024 * ((n:ℝ)+1) / ε^2 := by
  have he0 := he.1
  have he1 := he.2
  let k := ε/(6+ε)
  have hk : 0 < k := by unfold k; positivity
  have hu : k ≤ 1/7 := (div_le_iff₀ (by positivity : 0 < 6+ε)).mpr (by linarith)
  have hl : ε/7 ≤ k := div_le_div_of_nonneg_left he0.le (by positivity) (by linarith)
  have hk1 : 0 < 1-k := by linarith
  have hm : ε^2 ≤ 64 * (k^2 * (1-k)) := by
    have ha := pow_le_pow_left₀ (by positivity) hl 2
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg k)]
  have ha : 16 * ((n:ℝ)+1)/(k^2*(1-k)) ≤ 1024 * ((n:ℝ)+1)/ε^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)+1 by positivity)]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 16*((n:ℝ)+1)/(k^2*(1-k)) by positivity)
  change (⌈16*((n:ℝ)+1)/(k^2*(1-k))⌉₊ : ℝ) ≤ _
  linarith

end NFALM.Analysis
