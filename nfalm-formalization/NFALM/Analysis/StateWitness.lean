import NFALM.Analysis.InitialStep
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem expand_sound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (hl : l < n) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h)
    (hs : soundRows A M n par s) (ρ : ℝ) (T : Batch Sym h)
    (ht : T ∈ (expand A M.toHMMParams n par l q s b ρ).support) (i : Row par) :
    T.getD i.val ∅ ⊆ words A M (n-l) {q} b := by
  rw [words_singleton A M n l hl q b]
  intro z hz
  rw [atomSet_mem]
  unfold expand at ht
  have hrow := row_support _ _ ∅ T ht i
  simp only [pmf_bind_eq,pmf_pure_eq,PMF.mem_support_bind_iff,PMF.support_pure,
    Set.mem_singleton_iff] at hrow
  obtain ⟨kept,hk,he⟩ := hrow
  rw [he] at hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hj,hfirst⟩ := Finset.mem_filter.mp hj
  obtain ⟨e,he,he'⟩ := Finset.mem_biUnion.mp (reduce_support _ _ hk hj)
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he'
  exact CanonicalAtom.step _ _ _ e a he hfirst (hs _ _ i a ha)

theorem expand_median (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h)
    (hE : (edges A M.toHMMParams n l q b).Nonempty) :
    let ρ := commonRate A M.toHMMParams n l q s b hE
    (expand A M.toHMMParams n par l q s b ρ).map (batchMedian par ρ) =
      (drawNode A M n par l q b s).map (stored l q b) := by
  intro ρ
  rw [drawNode,oracleNode,dite_eq_left hE]
  simp only [map_eq_bind,PMF.bind_bind,PMF.pure_bind,finishNode,pmf_bind_eq,pmf_pure_eq,
    stored,writeRow,and_self,ite_true,PMF.bind_const]
  rfl

theorem expansion_products (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h)
    (hE : (edges A M.toHMMParams n l q b).Nonempty)
    (hr : 0 < commonRate A M.toHMMParams n l q s b hE)
    (j : Atom Sym h → Branch Sym Q h) (f : PathMap Sym Q h)
    (F : Finset (Row par × Atom Sym h))
    (hj : ∀ i ∈ F, (tagged (j i.2)).2 = i.2 ∧ legalBranch A M n l q b (j i.2) ∧
      readPath M par f s i = (oldHit M.toHMMParams s i.1 (j i.2)).toReal) :
    let ρ := commonRate A M.toHMMParams n l q s b hE
    ex (expand A M.toHMMParams n par l q s b ρ) (fun t =>
      ∏ i ∈ F, ENNReal.ofReal (batchHit par ρ t (atomWeight M.toHMMParams b) i)) =
        ∏ i ∈ F, ENNReal.ofReal (readPath M par f s i) := by
  intro ρ
  have hi (r) : Set.InjOn j ↑(rowSlice F r) := by
    intro x hx y hy he
    exact (hj (r,x) ((rowSlice_mem F r x).mp hx)).1.symm.trans ((congrArg (fun a => (tagged a).2) he).trans (hj (r,y) ((rowSlice_mem F r y).mp hy)).1)
  have he := expand_product A M.toHMMParams n par l q s b hE hr
    (fun r => (rowSlice F r).image j) (by
      intro r a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      exact (hj (r,z) ((rowSlice_mem F r z).mp hz)).2.1)
  simp only [Finset.prod_image (hi _),rowSlice_product] at he
  refine Eq.trans (ex_support_congr _ ?_) (he.trans ?_)
  · intro t _
    refine Finset.prod_congr rfl fun i hI => ?_
    rw [batchHit_real,(hj i hI).1]
  · refine Finset.prod_congr rfl fun i hI => ?_
    rw [(hj i hI).2.2]
    exact (ENNReal.ofReal_toReal (scoreAtom_finite _ _ _ _ _)).symm

theorem state_witness (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (hn : 0 < par.ns)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (hm : (l,q,b) ∈ checks A n h)
    (hw : 0 < suffixMass A M (n-l) {q} b) :
    MomentWitness (oracle A M n par) n par (suffixMass A M (n-l) {q} b)
      (fun t => (t.1.1.node (.mid l q) b).What) := by
  obtain ⟨hs,hb⟩ := (check_mem A n h l q b).mp hm
  have hl := ((mem_schedule_iff A n l q).mp hs).1
  have hE := (edges_iff_mass A M n l hl q b).mpr hw
  obtain ⟨D,P,hp,hc,hlaw⟩ := (oracle_history A M n par hk).saved l q b ⟨⟨hs,hb⟩,by simp⟩
  let T : Target Q h := ⟨n-l,{q},b,0⟩
  let root : Position Q h := ⟨0,.mid l q,b⟩
  have hroot (z) (hz : z ∈ T.atoms A M) : OnPath A M n T z root := by
    change z ∈ words A M (n-l) {q} b at hz
    rw [words_singleton A M n l hl q b,atomSet_mem] at hz
    simpa [OnPath,T,root,before,remaining,afterLabel,Constraint.evalFrom] using hz
  have step (z) (hz : z ∈ T.atoms A M) := path_branch A M n T z root l q b rfl rfl (hroot z hz)
  obtain ⟨e,he⟩ := hE
  have : Nonempty (Branch Sym Q h) := ⟨(e,[],[])⟩
  choose! j hj using step
  let f := fun z => root.advance (j z).1
  have hf : ValidPaths A M n T D f :=
    fun z hz => ⟨(hj z hz).2.2,hc _ (hj z hz).2.1.1⟩
  let hE' : (edges A M.toHMMParams n l q b).Nonempty := ⟨e,he⟩
  let ρ := fun s => commonRate A M.toHMMParams n l q s b hE'
  have hr (s) (hs : s ∈ P.support) : (1-par.kappa)/T.mass A M ≤ ρ s :=
    common_rate_lower A M n l q b par.kappa hk.2 _ hE'
      (fun e he => (hp.rates s hs _ _ (hc e he) (productive_edge A M n l q b e he).2.1).1)
  apply witness_from_paths A M n par hk.2 hn T hw (by simp [T]; omega) D P hp f hf
    (fun _ _ => rfl) ρ hr (fun s => expand A M.toHMMParams n par l q s b (ρ s))
    (fun s => finite_expand _ _ _ _ _ _ _ _ _)
    (fun s hs => expand_sound A M n par l hl q b s (hp.sound s hs) (ρ s))
  · intro s hs F hF
    apply expansion_products A M n par l q b s hE' ((div_pos (sub_pos.mpr hk.2) hw).trans_le
      (hr s hs)) j f F
    intro i hi
    obtain ⟨he,hj,_⟩ := hj i.2 (hF i hi)
    have he' : (tagged (j i.2)).2 = i.2 := by simpa [root,remaining] using he.symm
    refine ⟨he',hj,?_⟩
    have hs : remaining 1 i.2 = (j i.2).2 :=
      (split_cons 0 i.2 (j i.2) (by simpa [remaining] using he'.symm)).1
    simp only [readPath,f,root,Position.advance,zero_add,hs,oldHit,childNode]
  · rw [PMF.map_comp] at hlaw
    refine Eq.trans ?_ hlaw.symm
    rw [PMF.map_bind]
    congr 1
    funext s
    exact expand_median A M n par l q b s hE'

#print axioms state_witness
end
end NFALM.Analysis
