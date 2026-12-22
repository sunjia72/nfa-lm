import NFALM.Analysis.OracleOverflow

namespace NFALM.Analysis
open Program
open scoped Classical
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

/-- Lower-rate precondition on productive children of a single update. -/
def ready (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ) (l : ℕ) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) : Prop :=
  ∀ e ∈ edges A M.toHMMParams n l q b,
    (1-par.kappa)/stateMass A M n e.2.1 (some e.2.2) ≤ (s.node e.2.1 (some e.2.2)).p

def within (κ W w : ℝ) : Prop := W/(1+κ) ≤ w ∧ w ≤ W/(1-κ)

theorem oracle_node_invariant (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (out : Node ℝ Sym h × Bool) (ho : out ∈ (oracleNode A M n par l q s b).support) :
    let W := suffixMass A M (n-l) {q} b
    (0 < W → accurate par.kappa W out.1.p) ∧
    (out.2 = false → 0 < W ∧ ¬ within par.kappa W out.1.What) := by
  intro W
  unfold oracleNode at ho
  split at ho
  · rename_i hE
    have hw : 0 < W := (edges_iff_mass A M n l hl q b).mp hE
    let ρ := commonRate A M.toHMMParams n l q s b hE
    have hlo : (1-par.kappa)/W ≤ ρ :=
      common_rate_lower A M n l q b par.kappa hk.2 _ hE hr
    rw [PMF.mem_support_bind_iff] at ho
    obtain ⟨T,_,hd⟩ := ho
    rw [map_eq_bind, PMF.mem_support_bind_iff] at hd
    obtain ⟨d,hfin,hpair⟩ := hd
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hpair
    subst out
    rw [finishNode, pmf_bind_eq, PMF.mem_support_bind_iff] at hfin
    obtain ⟨S,_,hS⟩ := hfin
    rw [pmf_pure_eq, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst d
    refine ⟨fun _ => (corrected_valid hk.1 hk.2 hw hlo (batchMedian par ρ T)).1, ?_⟩
    intro he
    refine ⟨hw,fun hw' => ?_⟩
    have ha := tentative_accurate hk.1 hk.2 hw hlo (w := batchMedian par ρ T) hw'
    exact Bool.noConfusion ((decide_eq_true ha).symm.trans he)
  · rename_i hE
    simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
    subst out
    exact ⟨fun hw => (hE ((edges_iff_mass A M n l hl q b).mpr hw)).elim, by simp⟩

omit [DecidableEq Sym] in
theorem mem_schedule_iff (A : Constraint Sym Q) (n l : ℕ) (q : Q) :
    (l,q) ∈ schedule A n ↔ l < n ∧ q ∈ layerStates A l := by
  simp [schedule]

omit [DecidableEq Sym] in
theorem schedule_desc (A : Constraint Sym Q) (n : ℕ) :
    (schedule A n).Pairwise (fun x y => y.1 ≤ x.1) := by
  unfold schedule
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (by intros; exact le_rfl)
  · rw [List.pairwise_reverse]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i j hij x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact le_of_lt hij

theorem ready_write (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b c : Option (Fin h)) (d : Node ℝ Sym h)
    (hr : ready A M n par l q s b) : ready A M n par l q (writeRow l q c s d) b := by
  intro e he
  have hne : e.2.1 ≠ .mid l q := by
    obtain ⟨a,_,ho⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u,hu,hc⟩ := Finset.mem_biUnion.mp ho
    obtain ⟨b',_,rfl⟩ := Finset.mem_image.mp hc
    unfold Program.succ at hu
    split at hu
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
      simp
    · split at hu <;> simp at hu
      subst u; simp
  simpa [writeRow,hne] using hr e he

theorem labels_frame (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (bs : List (Option (Fin h)))
    (t : Rep Q ℝ Sym h × Bool) (ht : t ∈ (oracleLabels A M n par l q bs s).support)
    (b : Option (Fin h)) (hb : b ∉ bs) : t.1.node (.mid l q) b = s.node (.mid l q) b := by
  induction bs generalizing s t with
  | nil =>
    simp [oracleLabels, pass] at ht
    subst t; rfl
  | cons c cs ih =>
    rw [oracleLabels] at ht
    obtain ⟨d,_,v,hv,rfl⟩ := chain_support ht
    simp only [List.mem_cons,not_or] at hb
    simpa [writeRow,hb.1] using ih _ v hv hb.2

def validAt (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h)) :=
  0 < suffixMass A M (n-l) {q} b →
    accurate par.kappa (suffixMass A M (n-l) {q} b) (s.node (.mid l q) b).p

def missedAt (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h)) :=
  0 < suffixMass A M (n-l) {q} b ∧
    ¬ within par.kappa (suffixMass A M (n-l) {q} b) (s.node (.mid l q) b).What

theorem labels_invariant (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (bs : List (Option (Fin h))) (hn : bs.Nodup)
    (hr : ∀ b, ready A M n par l q s b)
    (t : Rep Q ℝ Sym h × Bool) (ht : t ∈ (oracleLabels A M n par l q bs s).support) :
    (∀ b ∈ bs, validAt A M n par t.1 l q b) ∧
    (t.2 = false → ∃ b ∈ bs, missedAt A M n par t.1 l q b) := by
  induction bs generalizing s t with
  | nil =>
    simp [oracleLabels, pass] at ht
    subst t; simp
  | cons c cs ih =>
    rw [oracleLabels] at ht
    obtain ⟨d,hd,v,hv,rfl⟩ := chain_support ht
    obtain ⟨hc,hn⟩ := List.nodup_cons.mp hn
    have he : v.1.node (.mid l q) c = d.1 := by
      rw [labels_frame A M n par l q _ cs v hv c hc]
      simp [writeRow]
    obtain ⟨ha,hb⟩ := oracle_node_invariant A M n par hk l hl q s c (hr c) d hd
    obtain ⟨hu,hf⟩ := ih _ hn (fun b => ready_write A M n par l q s b c d.1 (hr b)) v hv
    constructor
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · simpa [validAt,he] using ha
      · exact hu b hmem
    · intro hfail
      rcases Bool.and_eq_false_iff.mp hfail with h | h
      · exact ⟨c, by simp, by simpa [missedAt,he] using hb h⟩
      · obtain ⟨b,hb,hmiss⟩ := hf h
        exact ⟨b,List.mem_cons_of_mem _ hb,hmiss⟩

def processed (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) (todo : List (ℕ × Q)) : Prop :=
  (∀ b : Fin h, (s.node .final (some b)).p = 1) ∧
  ∀ l q, (l,q) ∈ schedule A n → (l,q) ∉ todo → ∀ b ∈ labels h l, validAt A M n par s l q b

theorem processed_ready (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h)
    (hq : q ∈ layerStates A l) (tail : List (ℕ × Q))
    (ho : ∀ x ∈ tail, x.1 ≤ l) (hp : processed A M n par s ((l,q)::tail)) (b : Option (Fin h)) :
    ready A M n par l q s b := by
  intro e he
  have hw := (productive_edge A M n l q b e he).2.1
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
  obtain ⟨u,hu,hb⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
  unfold Program.succ at hu
  split at hu
  · rename_i hl
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    have hm : (l+1,t) ∈ schedule A n :=
      (mem_schedule_iff A n _ _).mpr ⟨hl, by
        rw [layerStates]
        exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ht⟩⟩⟩
    have hn : (l+1,t) ∉ (l,q)::tail := by
      intro hm'
      rcases List.mem_cons.mp hm' with h | h
      · simp at h
      · exact (Nat.not_succ_le_self l) (ho _ h)
    exact (hp.2 _ _ hm hn (some c) (by simp [labels]) hw).1
  · split at hu <;> simp at hu
    subst u
    change (1-par.kappa)/1 ≤ (s.node .final (some c)).p
    rw [hp.1, div_one]
    linarith [hk.1]

theorem run_frame (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (u : (Rep Q ℝ Sym h × ℕ) × Bool)
    (hu : u ∈ (oracleRun A M n par todo s).support) (l : ℕ) (q : Q)
    (hn : (l,q) ∉ todo) (b : Option (Fin h)) :
    u.1.1.node (.mid l q) b = s.node (.mid l q) b := by
  induction todo generalizing s u with
  | nil =>
    simp [oracleRun,pass] at hu
    subst u; rfl
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    rw [oracleRun] at hu
    obtain ⟨out,ht,w,hw,rfl⟩ := chain_support hu
    obtain ⟨v,hv,y,hy,rfl⟩ := chain_support hw
    simp [pass] at hy
    subst y
    simp only [List.mem_cons, not_or] at hn
    have hne : UState.mid l q ≠ .mid k t := by simpa using hn.1
    exact (ih _ v hv hn.2).trans (oracle_local A M n k t par s out _ ht _ hne b).symm

theorem schedule_invariant (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (hsub : todo ⊆ schedule A n) (hn : todo.Nodup)
    (ho : todo.Pairwise (fun x y => y.1 ≤ x.1)) (hp : processed A M n par s todo)
    (u : (Rep Q ℝ Sym h × ℕ) × Bool) (hu : u ∈ (oracleRun A M n par todo s).support) :
    processed A M n par u.1.1 [] ∧
    (u.2 = false → ∃ x ∈ todo, ∃ b ∈ labels h x.1, missedAt A M n par u.1.1 x.1 x.2 b) := by
  induction todo generalizing s u with
  | nil =>
    simp [oracleRun,pass] at hu
    subst u
    exact ⟨hp, by simp⟩
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [oracleRun] at hu
    obtain ⟨out,ht,w,hw,rfl⟩ := chain_support hu
    obtain ⟨v,hv,y,hy,rfl⟩ := chain_support hw
    simp [pass] at hy
    subst y
    obtain ⟨hnot,huniq⟩ := List.nodup_cons.mp hn
    obtain ⟨hdesc,horder⟩ := List.pairwise_cons.mp ho
    obtain ⟨hl,hq⟩ := (mem_schedule_iff A n l q).mp (hsub (by simp))
    have hlabels : (labels h l).Nodup := by
      unfold labels
      split
      · simp
      · exact List.Nodup.map (fun _ _ h => Option.some.inj h) (List.nodup_finRange _)
    obtain ⟨hok,hfail⟩ := labels_invariant A M n par hk l hl q s _ hlabels
      (processed_ready A M n par hk l q s hq xs hdesc hp) out ht
    have hlocal := oracle_local A M n l q par s out _ ht
    have hp' : processed A M n par out.1 xs := by
      constructor
      · intro b
        rw [← hlocal .final (by simp), hp.1]
      · intro k t hm hnx b hb
        by_cases he : (k,t) = (l,q)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact hok b hb
        · have hne : UState.mid k t ≠ .mid l q := by simpa using he
          unfold validAt
          rw [← hlocal _ hne]
          exact hp.2 k t hm (by simp only [List.mem_cons, he, hnx, or_self, not_false_eq_true]) b hb
    obtain ⟨hu',hf⟩ := ih out.1 (fun {_} h => hsub (List.mem_cons_of_mem _ h)) huniq horder hp' v hv
    refine ⟨hu',?_⟩
    intro hbad
    change (out.2 && (v.2 && true)) = false at hbad
    rw [Bool.and_true] at hbad
    rcases Bool.and_eq_false_iff.mp hbad with h | h
    · obtain ⟨b,hb,hmiss⟩ := hfail h
      refine ⟨(l,q), by simp, b, hb, ?_⟩
      change missedAt A M n par v.1.1 l q b
      unfold missedAt
      rw [run_frame A M n par xs out.1 v hv l q hnot b]
      exact hmiss
    · obtain ⟨x,hx,hx'⟩ := hf h
      exact ⟨x,List.mem_cons_of_mem _ hx,hx'⟩

#print axioms schedule_invariant
end NFALM.Analysis
