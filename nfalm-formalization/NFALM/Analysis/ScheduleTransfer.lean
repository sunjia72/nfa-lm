import NFALM.Analysis.Canonical
import NFALM.Analysis.StateEstimates

namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section

theorem ex_fixed {α : Type} (P : PMF α) (f : α → ℝ≥0∞) (v : ℝ≥0∞)
    (hf : ∀ a ∈ P.support, f a = v) : ex P f = v :=
  (ex_support_congr P (g := fun _ => v) hf).trans (ex_constant P v)

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem run_unchanged (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (t : CorrectedOutcome Q Sym h)
    (ht : t ∈ (oracleRun A M n par todo s).support) (u : UState Q)
    (hu : ∀ x ∈ todo, u ≠ .mid x.1 x.2) (b : Option (Fin h)) :
    t.1.1.node u b = s.node u b := by
  induction todo generalizing s t with
  | nil =>
    simp [oracleRun,pass] at ht
    subst t
    rfl
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [oracleRun] at ht
    obtain ⟨out,ho,w,hw,rfl⟩ := chain_support ht
    obtain ⟨v,hv,y,hy,rfl⟩ := chain_support hw
    simp [pass] at hy
    subst y
    exact (ih _ v hv (fun x hx => hu x (List.mem_cons_of_mem _ hx))).trans
      (oracle_local A M n l q par s out _ ho _ (hu (l,q) (by simp)) b).symm

theorem labels_transfer (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (u : UState Q) (c : Option (Fin h))
    (hu : u ≠ .mid l q)
    (f g : Node ℝ Sym h → ℝ≥0∞)
    (he : ∀ s, ready A M n par l q s b →
      ex (oracleNode A M n par l q s b) (fun d => f d.1) = g (s.node u c))
    (bs : List (Option (Fin h))) (hn : bs.Nodup) (hb : b ∈ bs)
    (s : Rep Q ℝ Sym h) (hr : ready A M n par l q s b) :
    ex (oracleLabels A M n par l q bs s) (fun t => f (t.1.node (.mid l q) b)) =
      g (s.node u c) := by
  induction bs generalizing s with
  | nil => simp at hb
  | cons a bs ih =>
    obtain ⟨hna,hns⟩ := List.nodup_cons.mp hn
    rw [oracleLabels,chain,ex_bind]
    simp only [ex_map]
    rcases List.mem_cons.mp hb with rfl|hb
    · refine Eq.trans (ex_support_congr _ ?_) (he s hr)
      intro d _
      apply ex_fixed
      intro t ht
      rw [labels_frame A M n par l q _ bs t ht _ hna]
      simp [writeRow]
    · apply ex_fixed
      intro d _
      rw [ih hns hb _ (ready_write A M n par l q s b a d.1 hr)]
      simp [writeRow,hu]

theorem ex_run_cons (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (f : Rep Q ℝ Sym h → ℝ≥0∞) :
    ex (oracleRun A M n par ((l,q)::xs) s) (fun t => f t.1.1) =
      ex (oracleLabels A M n par l q (labels h l) s) (fun d =>
        ex (oracleRun A M n par xs d.1) (fun t => f t.1.1)) := by
  rw [oracleRun]
  simp only [chain,ex_bind,ex_map,pass,ex_pure]

theorem run_transfer (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (hb : b ∈ labels h l)
    (u : UState Q) (c : Option (Fin h))
    (hu : ∀ k ≤ l, ∀ t, u ≠ .mid k t)
    (f g : Node ℝ Sym h → ℝ≥0∞)
    (he : ∀ s, ready A M n par l q s b →
      ex (oracleNode A M n par l q s b) (fun d => f d.1) = g (s.node u c))
    (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (hm : (l,q) ∈ todo)
    (hsub : todo ⊆ schedule A n) (hn : todo.Nodup)
    (ho : todo.Pairwise (fun x y => y.1 ≤ x.1)) (hp : processed A M n par s todo) :
    ex (oracleRun A M n par todo s) (fun t => f (t.1.1.node (.mid l q) b)) =
      ex (oracleRun A M n par todo s) (fun t => g (t.1.1.node u c)) := by
  induction todo generalizing s with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    obtain ⟨hnot,huniq⟩ := List.nodup_cons.mp hn
    obtain ⟨hdesc,horder⟩ := List.pairwise_cons.mp ho
    obtain ⟨hl,hq⟩ := (mem_schedule_iff A n k v).mp (hsub (by simp))
    have hlabels : (labels h k).Nodup := by
      unfold labels
      split
      · simp
      · exact List.Nodup.map (fun _ _ h => Option.some.inj h) (List.nodup_finRange _)
    rw [ex_run_cons _ _ _ _ _ _ _ _ (fun t => f (t.node (.mid l q) b)),
        ex_run_cons _ _ _ _ _ _ _ _ (fun t => g (t.node u c))]
    rcases List.mem_cons.mp hm with hx|hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
      refine Eq.trans (ex_support_congr _ ?_) ((labels_transfer A M n par l q b u c
        (hu l le_rfl q) f g he _ hlabels hb s
        (processed_ready A M n par hk l q s hq xs hdesc hp b)).trans ?_)
      · intro out _
        apply ex_fixed
        intro t ht
        rw [run_frame A M n par xs _ t ht l q hnot b]
      · symm
        apply ex_fixed
        intro out hout
        apply ex_fixed
        intro t ht
        rw [run_unchanged A M n par xs _ t ht u (fun x hx => hu _ (hdesc x hx) _) c,
          ← oracle_local A M n l q par s out _ hout u (hu l le_rfl q) c]
    · apply ex_support_congr
      intro out ht
      obtain ⟨hok,_⟩ := labels_invariant A M n par hk k hl v s _ hlabels
        (processed_ready A M n par hk k v s hq xs hdesc hp) out ht
      have hlocal := oracle_local A M n k v par s out _ ht
      apply ih out.1 hm (fun {_} h => hsub (List.mem_cons_of_mem _ h)) huniq horder
      constructor
      · intro a
        rw [← hlocal .final (by simp), hp.1]
      · intro i t hi hn a ha
        by_cases hx : (i,t) = (k,v)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
          exact hok a ha
        · have hne : UState.mid i t ≠ .mid k v := by simpa using hx
          unfold validAt
          rw [← hlocal _ hne]
          exact hp.2 i t hi (by simp [hx,hn]) a ha

def scoreAtom (M : HMMParams ℝ Sym h) (r : ℕ) (b : Option (Fin h))
    (z : Atom Sym h) (d : Node ℝ Sym h) :=
  normalizedHit (d.S r) z (d.p * atomWeight M b z)

/-- Suffixes with a canonical accepting path and positive HMM weight. -/
inductive CanonicalAtom (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) :
    UState Q → Option (Fin h) → Atom Sym h → Prop
  | terminal (c : Fin h) : CanonicalAtom A M n .final (some c) ([],[])
  | step (l : ℕ) (q : Q) (b : Option (Fin h)) (e : Edge Sym Q h) (z : Atom Sym h)
      (he : e ∈ edges A M.toHMMParams n l q b)
      (hf : firstSucc A n l q e.1 z.1 = some e.2.1)
      (hz : CanonicalAtom A M n e.2.1 (some e.2.2) z) :
      CanonicalAtom A M n (.mid l q) b (prependAtom e z)

theorem CanonicalAtom.positive {A : Constraint Sym Q} {M : HMM Sym h} {n : ℕ}
    {u : UState Q} {b : Option (Fin h)} {z : Atom Sym h}
    (ha : CanonicalAtom A M n u b z) : 0 < atomWeight M.toHMMParams b z := by
  induction ha with
  | terminal => simp [atomWeight,HMMParams.pathWeight]
  | step l q b e z he hf hz ih =>
    simpa [atomWeight,prependAtom,HMMParams.pathWeight] using
      mul_pos (productive_edge A M n l q b e he).1 ih

theorem single_node (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (r : Fin (par.ns * par.nt))
    (l : ℕ) (hl : l < n) (q : Q) (b : Option (Fin h)) (e : Edge Sym Q h) (z : Atom Sym h)
    (he : e ∈ edges A M.toHMMParams n l q b) (hf : firstSucc A n l q e.1 z.1 = some e.2.1)
    (hz : 0 < atomWeight M.toHMMParams (some e.2.2) z)
    (s : Rep Q ℝ Sym h) (hr : ready A M n par l q s b) :
    ex (oracleNode A M n par l q s b) (fun d =>
      scoreAtom M.toHMMParams r b (prependAtom e z) d.1) =
      scoreAtom M.toHMMParams r (some e.2.2) z (s.node e.2.1 (some e.2.2)) := by
  let F := fun i => if i = r then ({(e,z)} : Finset (Branch Sym Q h)) else ∅
  have ht := oracle_node_product A M n par hk l hl q s b hr ⟨e,he⟩ F (by
    intro i j hj
    by_cases hi : i = r
    · simp [F,hi] at hj
      subst j
      exact ⟨he,hf,hz⟩
    · simp [F,hi] at hj)
  have hone (g : Fin (par.ns * par.nt) → Branch Sym Q h → ℝ≥0∞) :
      (∏ i, ∏ j ∈ F i, g i j) = g r (e,z) := by
    rw [Finset.prod_eq_single r]
    · simp [F]
    · intro i _ hi; simp [F,hi]
    · simp
  simp only [hone] at ht
  exact ht

def inSchedule (A : Constraint Sym Q) (n h : ℕ) (b : Option (Fin h)) : UState Q → Prop
  | .final => True
  | .mid l q => (l,q) ∈ schedule A n ∧ b ∈ labels h l

theorem child_schedule (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (q : Q) (b : Option (Fin h)) (e : Edge Sym Q h) (hq : q ∈ layerStates A l)
    (he : e ∈ edges A M.toHMMParams n l q b) :
    inSchedule A n h (some e.2.2) e.2.1 ∧ ∀ k ≤ l, ∀ t, e.2.1 ≠ .mid k t := by
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
  obtain ⟨u,hu,hb⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
  unfold Program.succ at hu
  split at hu
  · rename_i hl
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨⟨(mem_schedule_iff A n _ _).mpr ⟨hl,?_⟩,by simp [labels]⟩,?_⟩
    · rw [layerStates]
      exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ht⟩⟩
    · intro k hk t'
      simp [show l+1 ≠ k by omega]
  · split at hu <;> simp at hu
    subst u; simp [inSchedule]

theorem unit_expectation (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (r : Fin (par.ns * par.nt))
    (u : UState Q) (b : Option (Fin h)) (z : Atom Sym h)
    (hz : CanonicalAtom A M n u b z) (hu : inSchedule A n h b u) :
    ex (oracle A M n par) (fun t => scoreAtom M.toHMMParams r b z (t.1.1.node u b)) = 1 := by
  induction hz with
  | terminal c =>
    apply ex_fixed
    intro t ht
    rw [run_unchanged A M n par _ _ t ht .final (by simp) (some c)]
    simp [Rep.init,Node.terminal,scoreAtom,normalizedHit,atomWeight,HMMParams.pathWeight]
  | step l q b e z he hf hz ih =>
    obtain ⟨hm,hb⟩ := hu
    obtain ⟨hl,hq⟩ := (mem_schedule_iff A n l q).mp hm
    obtain ⟨hc,hne⟩ := child_schedule A M n l q b e hq he
    exact (run_transfer A M n par hk l q b hb e.2.1 (some e.2.2) hne _ _
      (single_node A M n par hk r l hl q b e z he hf hz.positive)
      _ Rep.init hm (List.Subset.refl _) (schedule_unique A n) (schedule_desc A n)
      ⟨fun _ => rfl,fun _ _ hx hn => (hn hx).elim⟩).trans (ih hc)

#print axioms unit_expectation
end
end NFALM.Analysis
