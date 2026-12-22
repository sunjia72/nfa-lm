import NFALM.Analysis.Amplification

/-! The fixed-word guarantee also applies when there is no accepting word.
The algorithm never queries a productive edge in this case. -/
namespace NFALM.Analysis
open Program
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

omit [DecidableEq Sym] in
theorem reach_append (A : Constraint Sym Q) (x : List Sym) (a : Sym) (q : Q)
    (hq : q ∈ A.evalFrom {A.start} x) (t : Q) (ht : t ∈ A.step q a) :
    t ∈ A.evalFrom {A.start} (x ++ [a]) := by
  simp only [Constraint.evalFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact Finset.mem_biUnion.mpr ⟨q,hq,ht⟩

theorem productive_reaches (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n k : ℕ)
    (x : List Sym) (q : Q) (hq : q ∈ A.evalFrom {A.start} x) (b : Option (Fin h))
    (hp : productiveAux A M n k (.mid x.length q) b = true) : (A.lang n).Nonempty := by
  induction k generalizing x q b with
  | zero => simp [productiveAux] at hp
  | succ k ih =>
    rw [productiveAux, decide_eq_true_eq] at hp
    obtain ⟨a,u,hu,c,_,hc⟩ := hp
    unfold Program.succ at hu
    split at hu
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
      apply ih (x ++ [a]) t (reach_append A x a q hq t ht) (some c)
      simpa using hc
    · split at hu
      · rename_i hstep
        obtain ⟨t,ht⟩ := hstep.2
        obtain ⟨ht,ha⟩ := Finset.mem_inter.mp ht
        exact ⟨x ++ [a], by simpa using hstep.1, t,
          Finset.mem_inter.mpr ⟨reach_append A x a q hq t ht, ha⟩⟩
      · simp at hu

theorem empty_no_edges (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (x : List Sym) (q : Q) (hq : q ∈ A.evalFrom {A.start} x) (b : Option (Fin h))
    (ha : ¬ (A.lang n).Nonempty) : ¬ (edges A M n x.length q b).Nonempty := by
  rintro ⟨e,he⟩
  obtain ⟨a,_,hu⟩ := Finset.mem_biUnion.mp he
  obtain ⟨u,hu,hb⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨c,hc,_⟩ := Finset.mem_image.mp hb
  apply ha
  apply productive_reaches A M n (n - (x.length+1) + 1) x q hq b
  rw [productiveAux, decide_eq_true_eq]
  exact ⟨a,u,hu,c,(Finset.mem_filter.mp hc).2⟩

theorem estimate_empty (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (x : List Sym) (par : Params ℝ) (s : Rep Q ℝ Sym h) (ha : ¬ (A.lang n).Nonempty) :
    estimateRep pmfRandom A M n par x (A.evalFrom {A.start} x) s = PMF.pure 0 := by
  have he (b : Fin h) : ¬ ((A.evalFrom {A.start} x).filter
      fun q => (edges A M n x.length q (some b)).Nonempty).Nonempty := by
    rintro ⟨q,hq⟩
    obtain ⟨hq,hpos⟩ := Finset.mem_filter.mp hq
    exact empty_no_edges A M n x q hq (some b) ha hpos
  unfold estimateRep
  split
  · rfl
  simp only [he, dite_false, pmf_pure_eq, pmf_bind_eq]
  have hzero (l : List (Fin h)) : l.mapM (fun _ => PMF.pure (0:ℝ)) =
      PMF.pure (List.replicate l.length (0:ℝ)) := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.mapM_cons, pmf_bind_eq, PMF.pure_bind, ih]
      simp [List.replicate_succ, pmf_bind_eq, pmf_pure_eq]
  rw [hzero, PMF.pure_bind]
  simp

#print axioms estimate_empty
end NFALM.Analysis
