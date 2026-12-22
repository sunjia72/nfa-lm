import NFALM.Analysis.PathInvariant
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}
abbrev RepLaw (Sym Q : Type) (h : ℕ) := PMF (Rep Q ℝ Sym h)

def stored (l : ℕ) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h) :=
  (s.node (.mid l q) b).What

structure SamplerInv (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (D : Available Q h) (P : RepLaw Sym Q h) : Prop where
  paths : PathBound A M n par D P
  sound : ∀ s ∈ P.support, soundRows A M n par s
  live : ∀ s ∈ P.support, s.fail = false
  rates : ∀ s ∈ P.support, ∀ u b, D u b → 0 < stateMass A M n u b →
    accurate par.kappa (stateMass A M n u b) (s.node u b).p

structure History (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (D : Available Q h) (P : RepLaw Sym Q h) : Prop extends SamplerInv A M n par D P where
  saved : ∀ l q b, D (.mid l q) b → ∃ D' P', SamplerInv A M n par D' P' ∧
    (∀ e ∈ edges A M.toHMMParams n l q b, D' e.2.1 (some e.2.2)) ∧
    P.map (stored l q b) = (P'.bind (drawNode A M n par l q b)).map (stored l q b)

theorem history_init (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) :
    History A M n par (baseAvailable Q h) (PMF.pure Rep.init) := by
  refine ⟨⟨path_init A M n par hk.2,?_,?_,?_⟩,?_⟩
  · intro s hs u b i z hz
    simp at hs
    subst s
    cases u <;> cases b <;> simp [Rep.init,Node.terminal,Node.default] at hz
    subst z
    exact .terminal _
  · intro s hs
    simp at hs
    subst s
    rfl
  · intro s hs u b hu _
    simp at hs
    subst s
    change u = .final at hu
    subst u
    cases b <;> simp [stateMass,Rep.init,Node.terminal,Node.default,accurate,hk.1]
  · intro l q b h
    simp [baseAvailable] at h

set_option maxHeartbeats 600000 in
theorem history_step (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (b : Option (Fin h)) (P : RepLaw Sym Q h) (D : Available Q h)
    (hc : ∀ e ∈ edges A M.toHMMParams n l q b, D e.2.1 (some e.2.2))
    (hp : History A M n par D P) :
    History A M n par (addAvailable D l q b) (P.bind (drawNode A M n par l q b)) := by
  have hr (s) (hs : s ∈ P.support) : ready A M n par l q s b := fun e he =>
    (hp.rates s hs _ _ (hc e he) (productive_edge A M n l q b e he).2.1).1
  refine ⟨⟨path_update A M n par hk l hl q b P D hr hc hp.paths,?_,?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨s,hs,ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact sound_node A M n par l q s b (hp.sound s hs) d hd
  · intro t ht
    obtain ⟨s,hs,ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact hp.live s hs
  · intro t ht u c hu hw
    obtain ⟨s,hs,ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    simp only [writeRow]
    split
    · rename_i he
      obtain ⟨hu,hb⟩ := he
      subst u c
      exact (oracle_node_invariant A M n par hk l hl q s b (hr s hs) d hd).1 hw
    · rename_i hn
      exact hp.rates s hs u c (hu.resolve_right hn) hw
  · intro k v c hu
    by_cases he : UState.mid k v = .mid l q ∧ c = b
    · obtain ⟨he,rfl⟩ := he
      obtain ⟨rfl,rfl⟩ := UState.mid.inj he
      exact ⟨D,P,hp.toSamplerInv,hc,rfl⟩
    obtain ⟨D',P',hi,he',hm⟩ := hp.saved k v c (hu.resolve_right he)
    refine ⟨D',P',hi,he',Eq.trans ?_ hm⟩
    rw [PMF.map_bind]
    conv_rhs => rw [map_eq_bind]
    congr 1
    funext s
    rw [drawNode,PMF.map_comp]
    have eq : stored k v c ∘ (fun t : Node ℝ Sym h × Bool => writeRow l q b s t.1) =
        fun _ => stored k v c s := by
      funext t
      simp only [Function.comp_apply,stored,writeRow,ite_eq_right he]
    rw [eq]
    exact PMF.map_const _ _

theorem History.restrict {A : Constraint Sym Q} {M : HMM Sym h} {n : ℕ} {par : Params ℝ}
    {D E : Available Q h} {P : RepLaw Sym Q h} (hp : History A M n par D P)
    (he : ∀ u b, E u b → D u b) : History A M n par E P := by
  refine ⟨⟨?_,hp.sound,hp.live,fun s hs u b hm => hp.rates s hs u b (he u b hm)⟩,
    fun l q b hm => hp.saved l q b (he _ _ hm)⟩
  intro T hn B f hf
  exact hp.paths T hn B f (fun z hz => ⟨(hf z hz).1,he _ _ (hf z hz).2⟩)

def drawLabels (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (bs : List (Option (Fin h))) (s : Rep Q ℝ Sym h) :=
  (oracleLabels A M n par l q bs s).map Prod.fst

theorem history_labels (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (bs : List (Option (Fin h))) (P : RepLaw Sym Q h) (D : Available Q h)
    (hc : ∀ b, ∀ e ∈ edges A M.toHMMParams n l q b, D e.2.1 (some e.2.2))
    (hp : History A M n par D P) :
    History A M n par (fun u c => D u c ∨ (u = .mid l q ∧ c ∈ bs))
      (P.bind (drawLabels A M n par l q bs)) := by
  induction bs generalizing P D with
  | nil =>
    unfold drawLabels
    simpa [oracleLabels,pass,PMF.pure_map,PMF.bind_pure] using hp
  | cons b bs ih =>
    have he : P.bind (drawLabels A M n par l q (b::bs)) =
        (P.bind (drawNode A M n par l q b)).bind (drawLabels A M n par l q bs) := by
      unfold drawLabels drawNode
      simp only [oracleLabels,chain,PMF.map_bind,
        PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    rw [he]
    have ht := ih _ _ (fun c e he => Or.inl (hc c e he))
      (history_step A M n par hk l hl q b P D (hc b) hp)
    apply ht.restrict
    intro u c h
    simp only [addAvailable,List.mem_cons] at *
    tauto

#print axioms history_labels
end
end NFALM.Analysis
