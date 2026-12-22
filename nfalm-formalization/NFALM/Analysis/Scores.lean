import NFALM.Analysis.Positive
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem median_div (z : List ℝ) (d : ℝ) (hd : 0 < d) :
    median (z.map fun x => x / d) = median z / d := by
  let r := fun a b : ℝ => decide (a ≤ b)
  have hm := List.map_mergeSort (l := z) (f := fun x => x/d) (r := r) (s := r)
    (fun a _ b _ => by simp [r,div_le_div_iff_of_pos_right hd])
  change ((z.map _).mergeSort r).getD _ 0 = (z.mergeSort r).getD _ 0 / d
  rw [← hm,List.length_map,List.getD,List.getD,List.getElem?_map]
  cases (z.mergeSort r)[(z.length-1)/2]? <;> simp

theorem median_const {N : ℕ} (hn : 0 < N) (c : ℝ) :
    median (List.ofFn fun _ : Fin N => c) = c := by
  have he := median_mem_of_majority (List.ofFn fun _ : Fin N => c) c c (by
    rw [List.length_ofFn,countP_ofFn_eq_card N _ (fun x => c ≤ x ∧ x ≤ c)]
    simp; omega)
  exact le_antisymm he.2 he.1

/-- The output rule of compute, with the individual query draws already fixed. -/
def tableEstimate (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) {N : ℕ}
    (v : Fin N → Table Sym n) : Ratios Sym := fun k x a =>
  if h : k < n then computeOut A M.toHMMParams n (List.ofFn x ++ [a])
    (List.ofFn fun j => v j ⟨⟨k,h⟩,x,a⟩) else 0

theorem table_factor (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    {N : ℕ} (hn : 0 < N) (v : Fin N → Table Sym n)
    (hv : ∀ j, v j ∈ (core A M n ε δ).support) (k : ℕ) (hl : k < n)
    (x : Fin k → Sym) (a : Sym) :
    0 ≤ tableEstimate A M n v k x a ∧
    tableEstimate A M n v k x a = completionProb A M n (List.ofFn x ++ [a]) *
      ratioMedian (tableRatio A M n ∘ v) k x a := by
  let y := List.ofFn x ++ [a]
  let i : Address Sym n := ⟨⟨k,hl⟩,x,a⟩
  let z := fun j => v j i
  have hlen : y.length = k+1 := by simp [y]
  have hp := completionProb_nonneg A M n y
  rw [tableEstimate,dite_eq_left hl]
  change 0 ≤ computeOut _ _ _ y (List.ofFn z) ∧ computeOut _ _ _ y (List.ofFn z) =
    completionProb A M n y * _
  by_cases he : k+1 = n
  · have hyt := hlen.trans he
    have heq : computeOut A M.toHMMParams n y (List.ofFn z) = completionProb A M n y := by
      simp [completionProb,computeOut,hyt,Set.indicator,Constraint.lang]
    rw [heq]
    simp only [ratioMedian,Function.comp_def,tableRatio,dite_eq_left hl,ite_eq_left he,
      median_const hn,mul_one,and_true]
    exact hp
  have hy : y.length ≠ n := by omega
  have hc (j) : 0 ≤ z j ∧ (completionProb A M n y = 0 → z j = 0) :=
    core_valid A M n ε δ (v j) (hv j) i (show k+1 < n by omega)
  simp only [computeOut,ite_eq_right hy,likelihood_eq_prefixProb]
  by_cases hw : completionProb A M n y = 0
  · have hz : z = fun _ => 0 := funext fun j => (hc j).2 hw
    rw [hz,median_const hn,hw]; simp
  have hh : M.prefixProb y ≠ 0 := fun h => hw (by simp [completionProb,hy,h])
  rw [ite_eq_right hh]
  constructor
  · apply median_property _ (fun x => 0 ≤ x) le_rfl
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact (hc j).1
  · have hw' := lt_of_le_of_ne hp (Ne.symm hw)
    have hm : ratioMedian (tableRatio A M n ∘ v) k x a =
        median (List.ofFn z) / completionProb A M n y := by
      rw [← median_div _ _ hw',List.map_ofFn]
      simp only [ratioMedian,Function.comp_def,tableRatio,dite_eq_left hl,ite_eq_right he]
      change median (List.ofFn fun j => rel (completionProb A M n y) (z j)) = _
      simp only [rel,ite_eq_right hw]
    rw [hm,mul_div_cancel₀ _ hw]

#print axioms table_factor
end
end NFALM.Analysis
