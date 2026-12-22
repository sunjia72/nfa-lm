import NFALM.Analysis.History
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def completed (A : Constraint Sym Q) (n h : ℕ) (xs : List (ℕ × Q)) : Available Q h :=
  fun u b => inSchedule A n h b u ∧ ∀ x ∈ xs, u ≠ .mid x.1 x.2

def runState (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h) :=
  (oracleRun A M n par todo s).map (fun t => t.1.1)

theorem run_state_cons (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (xs : List (ℕ × Q)) (P : RepLaw Sym Q h) :
    P.bind (runState A M n par ((l,q)::xs)) =
      (P.bind (drawLabels A M n par l q (labels h l))).bind (runState A M n par xs) := by
  unfold runState drawLabels
  simp only [oracleRun,chain,pass,PMF.bind_bind,map_eq_bind,PMF.pure_bind]

theorem history_run (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (xs : List (ℕ × Q)) (P : RepLaw Sym Q h)
    (hsub : xs ⊆ schedule A n) (ho : xs.Pairwise (fun x y => y.1 ≤ x.1))
    (hp : History A M n par (completed A n h xs) P) :
    History A M n par (completed A n h []) (P.bind (runState A M n par xs)) := by
  induction xs generalizing P with
  | nil =>
    unfold runState
    simpa only [oracleRun,pass,PMF.pure_map,PMF.bind_pure] using hp
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [run_state_cons]
    obtain ⟨hdesc,horder⟩ := List.pairwise_cons.mp ho
    obtain ⟨hl,hq⟩ := (mem_schedule_iff A n l q).mp (hsub (by simp))
    have hc (b) (e) (he : e ∈ edges A M.toHMMParams n l q b) :
        completed A n h ((l,q)::xs) e.2.1 (some e.2.2) := by
      obtain ⟨hm,hne⟩ := child_schedule A M n l q b e hq he
      refine ⟨hm,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hne l le_rfl q
      · exact hne _ (hdesc a ha) _
    apply ih _ (fun {_} hx => hsub (List.mem_cons_of_mem _ hx)) horder
    apply (history_labels A M n par hk l hl q _ P _ hc hp).restrict
    intro u c hu
    obtain ⟨hm,hn⟩ := hu
    by_cases he : u = .mid l q
    · subst u
      exact Or.inr ⟨rfl,hm.2⟩
    · refine Or.inl ⟨hm,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact he
      · exact hn a ha

theorem oracle_history (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) :
    History A M n par (completed A n h []) ((oracle A M n par).map (fun t => t.1.1)) := by
  have hp : History A M n par (completed A n h (schedule A n)) (PMF.pure Rep.init) := by
    apply (history_init A M n par hk).restrict
    intro u b hu
    cases u with
    | final => rfl
    | mid l q => exact (hu.2 (l,q) hu.1.1 rfl).elim
  have he := history_run A M n par hk _ _ (List.Subset.refl _) (schedule_desc A n) hp
  rw [PMF.pure_bind] at he
  exact he

#print axioms oracle_history
end
end NFALM.Analysis
