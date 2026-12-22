import NFALM.Analysis.Distribution
namespace NFALM.Analysis
open Program
open scoped Classical
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

/-- At each candidate the table gives exactly the estimator law, even
conditional on the entire vector of precomputed repetitions. -/
theorem conditional_score (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (s : Fin par.nu → Rep Q ℝ Sym h)
    (k : ℕ) (hk : k < n) (x : Fin k → Sym) (a : Sym) :
    (ofFnM par.nu fun j => tableDraw A M n par (s j)).map
      (fun v => tableEstimate A M n v k x a) =
    compute pmfRandom A M.toHMMParams n ⟨par,List.ofFn s⟩ (List.ofFn x ++ [a]) := by
  let i : Address Sym n := ⟨⟨k,hk⟩,x,a⟩
  have hm := ofFnM_map par.nu (fun j => tableDraw A M n par (s j)) (fun _ t => t i)
  simp only [table_marginal] at hm
  rw [compute_pmf_eq]
  simp only [mapM_ofFn_pmf]
  unfold queryDraw asWord at hm
  rw [show i = ⟨⟨k,hk⟩,x,a⟩ from rfl] at hm
  dsimp only at hm
  rw [hm, PMF.map_comp, PMF.map_comp]
  simp only [tableEstimate,dite_eq_left hk]
  rfl

#print axioms conditional_score
end NFALM.Analysis
