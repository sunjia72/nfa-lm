import NFALM.Analysis.Amplification

/-! Semantic specification for the selection primitive in the indexed
cost model. The rank counts occurrences, including repeated values.
This file justifies substituting any correct selector. Its running time
is an assumption of the operation model. -/
namespace NFALM.Analysis
open Program
noncomputable section

/-- Zero-based rank. Ties may cover several consecutive ranks. -/
def HasRank (xs : List ℝ) (i : ℕ) (z : ℝ) : Prop :=
  xs.countP (fun x => decide (x < z)) ≤ i ∧ i < xs.countP (fun x => decide (x ≤ z))

theorem HasRank.unique {xs : List ℝ} {i : ℕ} {u v : ℝ}
    (hu : HasRank xs i u) (hv : HasRank xs i v) : u = v := by
  have h {x y : ℝ} (hx : HasRank xs i x) (hy : HasRank xs i y) : y ≤ x := by
    by_contra! hxy
    have hc : xs.countP (fun a => decide (a ≤ x)) ≤ xs.countP (fun a => decide (a < y)) := by
      apply List.countP_mono_left
      intro a _ ha
      exact decide_eq_true (lt_of_le_of_lt (of_decide_eq_true ha) hxy)
    exact (not_le_of_gt hx.2) (hc.trans hy.1)
  exact le_antisymm (h hv hu) (h hu hv)

theorem median_rank (xs : List ℝ) (hx : 0 < xs.length) :
    HasRank xs ((xs.length - 1) / 2) (median xs) := by
  let i := (xs.length - 1) / 2
  let ys := xs.mergeSort (fun a b : ℝ => decide (a ≤ b))
  have hp : ys.Perm xs := List.mergeSort_perm xs _
  have hi : i < ys.length := by rw [hp.length_eq]; unfold i; omega
  have hm : median xs = ys[i] := by
    unfold median
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have hs : ys.Pairwise (fun x y => decide (x ≤ y) = true) :=
    List.pairwise_mergeSort (fun x y z hxy hyz => by simp at *; linarith)
      (fun x y => by simpa using le_total x y) xs
  have hle (j k : ℕ) (hj : j < ys.length) (hk : k < ys.length) (h : j ≤ k) :
      ys[j] ≤ ys[k] := by
    rcases h.lt_or_eq with h | rfl
    · exact of_decide_eq_true (List.pairwise_iff_getElem.mp hs j k hj hk h)
    · exact le_rfl
  have hsplit (q : ℝ → Bool) (k : ℕ) :
      xs.countP q = (ys.take k).countP q + (ys.drop k).countP q := by
    rw [← hp.countP_eq q,← List.countP_append,List.take_append_drop]
  rw [hm]
  constructor
  · have h0 : (ys.drop i).countP (fun a => decide (a < ys[i])) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.getElem_drop]
      exact fun h => (not_lt_of_ge (hle i (i+j) hi (by simp at hj; omega) (by omega)))
        (of_decide_eq_true h)
    rw [hsplit _ i,h0,Nat.add_zero]
    exact List.countP_le_length.trans (by simp [i])
  · have h1 : (ys.take (i+1)).countP (fun a => decide (a ≤ ys[i])) =
        (ys.take (i+1)).length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.getElem_take]
      simp at hj
      exact decide_eq_true (hle j i (by omega) hi (by omega))
    rw [hsplit _ (i+1),h1,List.length_take,min_eq_left hi]
    exact Nat.lt_succ_of_le le_rfl |>.trans_le (Nat.le_add_right _ _)

/-- The lower median uses rank k-1 for 2k inputs and k for 2k+1.
No requirement is placed on the selector at out-of-range indices. -/
def selectedMedian (select : List ℝ → ℕ → ℝ) (xs : List ℝ) : ℝ :=
  if xs.length = 0 then 0 else select xs ((xs.length - 1) / 2)

theorem selectedMedian_eq (select : List ℝ → ℕ → ℝ)
    (hs : ∀ xs : List ℝ, ∀ i < xs.length, HasRank xs i (select xs i)) :
    selectedMedian select = Program.median := by
  funext xs
  by_cases hx : xs.length = 0
  · rw [List.length_eq_zero_iff.mp hx]
    simp [selectedMedian,Program.median,List.getD_eq_getElem?_getD]
  rw [selectedMedian,ite_eq_right hx]
  exact (hs xs _ (by omega)).unique (median_rank xs (by omega))

#print axioms median_rank
#print axioms selectedMedian_eq
end
end NFALM.Analysis
