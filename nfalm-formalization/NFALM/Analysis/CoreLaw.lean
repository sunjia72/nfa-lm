import NFALM.Analysis.PrefixMSE
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section

/-- All nonempty prefixes of length at most n, indexed by parent and symbol. -/
abbrev Address (Sym : Type) (n : ℕ) := Σ k : Fin n, (Fin k.val → Sym) × Sym
abbrev Table (Sym : Type) (n : ℕ) := Address Sym n → ℝ

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def asWord {n : ℕ} (i : Address Sym n) := List.ofFn i.2.1 ++ [i.2.2]

def tableDraw (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) : PMF (Table Sym n) :=
  let e := Fintype.equivFin (Address Sym n)
  (ofFnM _ fun i => queryDraw A M n par s (asWord (e.symm i))).map (fun v => v ∘ e)

theorem table_marginal (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) (i : Address Sym n) :
    (tableDraw A M n par s).map (fun t => t i) = queryDraw A M n par s (asWord i) := by
  let e := Fintype.equivFin (Address Sym n)
  rw [tableDraw,PMF.map_comp]
  exact (ofFnM_marginal _ (fun r => queryDraw A M n par s (asWord (e.symm r))) (e i)).trans
    (by rw [Equiv.symm_apply_apply])

def tableRatio (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (t : Table Sym n) : Ratios Sym :=
  fun k x a => if hn : k < n then
    if k+1 = n then 1 else rel (completionProb A M n (List.ofFn x ++ [a])) (t ⟨⟨k,hn⟩,x,a⟩)
    else 1

def core (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  (repRun A M n ε δ).bind (tableDraw A M n (thePar (h := h) A n ε δ))

def idealCore (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ) :=
  (oracle A M n par).bind fun u => tableDraw A M n par u.1.1

theorem extend_word (n k : ℕ) (hk : k < n) (x : Fin k → Sym) (a : Sym) :
    ∃ v : Fin n → Sym, pref v ⟨k,hk⟩ = List.ofFn x ++ [a] := by
  let y := List.ofFn x ++ [a]
  let w := y ++ List.replicate (n-(k+1)) a
  have hw : w.length = n := by simp [w,y]; omega
  have aux (m : ℕ) (he : w.length = m) : ∃ v : Fin m → Sym, List.ofFn v = w := by
    subst m
    exact ⟨w.get,List.ofFn_get w⟩
  obtain ⟨v,hv⟩ := aux n hw
  refine ⟨v,?_⟩
  rw [pref,hv]
  change (y ++ _).take (k+1) = y
  have hy : y.length = k+1 := by simp [y]
  exact hy ▸ List.take_left

theorem table_mse (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < par.nt)
    (hs : 16*((n:ℝ)+1)/(par.kappa^2 * (1-par.kappa)) ≤ par.ns)
    (k : ℕ) (hl : k < n) (x : Fin k → Sym) (a : Sym) :
    ex (idealCore A M n par) (fun t => ENNReal.ofReal ((tableRatio A M n t k x a - 1)^2)) ≤
      ENNReal.ofReal (par.kappa^2/8) := by
  by_cases he : k+1 = n
  · simp [tableRatio,hl,he]
  obtain ⟨v,hv⟩ := extend_word n k hl x a
  have hm := prefix_mse A M n par hk ht hs v ⟨k,hl⟩ (show k+1 < n by omega)
  rw [hv] at hm
  rw [idealCore,ex_bind]
  simp only [tableRatio,dite_eq_left hl,ite_eq_right he]
  refine le_trans (ex_support_congr _ ?_).le hm
  intro t _
  have hm' := ex_map (fun y : Table Sym n => y ⟨⟨k,hl⟩,x,a⟩) (tableDraw A M n par t.1.1)
    (fun z => ENNReal.ofReal ((rel (completionProb A M n (List.ofFn x ++ [a])) z - 1)^2))
  rw [table_marginal] at hm'
  exact hm'.symm

#print axioms table_mse
end
end NFALM.Analysis
