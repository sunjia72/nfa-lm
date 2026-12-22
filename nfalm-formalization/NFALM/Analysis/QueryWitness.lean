import NFALM.Analysis.StateWitness
namespace NFALM.Analysis
open Program Interface
open scoped ENNReal Classical
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem online_sound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (hl : l < n) (R B : Finset Q) (hB : B ⊆ R) (b : Fin h) (s : Rep Q ℝ Sym h)
    (hs : soundRows A M n par s) (ρ : ℝ) (T : Batch Sym h)
    (ht : T ∈ (onlineBatch A n par l R B s b ρ).support) (i : Row par) :
    T.getD i.val ∅ ⊆ words A M (n-l) R (some b) := by
  intro z hz
  unfold onlineBatch at ht
  have hrow := row_support _ _ ∅ T ht i
  simp only [pmf_bind_eq,pmf_pure_eq,PMF.mem_support_bind_iff,PMF.support_pure,
    Set.mem_singleton_iff] at hrow
  obtain ⟨kept,hk,he⟩ := hrow
  rw [he] at hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨q,hq,ha⟩ := Finset.mem_biUnion.mp (reduce_support _ _ hk (Finset.mem_filter.mp hj).1)
  obtain ⟨z,hchild,rfl⟩ := Finset.mem_image.mp ha
  have hm := hs (.mid l q) (some b) i z hchild
  rw [← atomSet_mem,← words_singleton A M n l hl,words_mem] at hm
  obtain ⟨hx,hy,hacc,hw⟩ := hm
  simp [cacheRow_correct] at hacc
  exact (words_mem _ _ _ _ _ _).mpr ⟨hx,hy,(cacheRow_correct A z.1 R).mpr ⟨q,hB hq,hacc⟩,hw⟩

theorem select_atom (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ) (hl : l < n)
    (R : Finset Q) (b : Fin h) (z : Atom Sym h) (hz : z ∈ words A M (n-l) R (some b)) :
    ∃ q ∈ R, firstIn A n l R z.1 = some q ∧ CanonicalAtom A M n (.mid l q) (some b) z ∧
      (edges A M.toHMMParams n l q (some b)).Nonempty := by
  obtain ⟨hx,hy,ha,hw⟩ := (words_mem _ _ _ _ _ _).mp hz
  have hn : l+z.1.length = n := by omega
  obtain ⟨q,hq,hc,hf⟩ := cached_exists R _ ((cacheRow_correct _ _ _).mp ha)
  have ht : CanonicalAtom A M n (.mid l q) (some b) z :=
    canonical_complete A M n l q _ _ _ ((cached_accepts A n l q z.1 hl hn).trans hc) hw
  refine ⟨q,hq,(cached_firstIn A n l R z.1 hl hn).trans hf,ht,?_⟩
  cases ht with
  | step _ _ _ e _ he _ _ => exact ⟨e,he⟩

theorem online_coordinates (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (R B : Finset Q) (b : Fin h) (s : Rep Q ℝ Sym h)
    (hB : B.Nonempty) (hp : ∀ q ∈ B, 0 < (s.node (.mid l q) (some b)).p)
    (sel : Atom Sym h → Q) (F : Finset (Row par × Atom Sym h))
    (hf : ∀ i ∈ F, sel i.2 ∈ B ∧ firstIn A n l R i.2.1 = some (sel i.2) ∧
      0 < atomWeight M.toHMMParams (some b) i.2) :
    let f := fun z => (⟨0,.mid l (sel z),some b⟩ : Position Q h)
    let ρ := B.inf' hB fun q => (s.node (.mid l q) (some b)).p
    ex (onlineBatch A n par l R B s b ρ) (fun t =>
      ∏ i ∈ F, ENNReal.ofReal (batchHit par ρ t (atomWeight M.toHMMParams (some b)) i)) =
        ∏ i ∈ F, ENNReal.ofReal (readPath M par f s i) := by
  intro f ρ
  have he := online_product A M.toHMMParams n par l R B s b hB hp (rowSlice F) sel
    (fun i z hz => hf (i,z) ((rowSlice_mem F i z).mp hz))
  simp only [rowSlice_product] at he
  simp only [batchHit_real]
  refine he.trans (Finset.prod_congr rfl fun i _ => ?_)
  simp only [readPath,f,remaining,List.drop_zero,Prod.mk.eta]
  exact (ENNReal.ofReal_toReal (scoreAtom_finite _ _ _ _ _)).symm

theorem query_witness (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (hn : 0 < par.ns) (x : Fin n → Sym) :
    QueryMoments A M n par x := by
  rintro ⟨i,b⟩ hz
  obtain ⟨_,hlt,hw⟩ := Finset.mem_filter.mp hz
  let y := pref x i
  let l := y.length
  let R := A.evalFrom {A.start} y
  let T : Target Q h := ⟨n-l,R,some b,1⟩
  let B := R.filter fun q => (edges A M.toHMMParams n l q (some b)).Nonempty
  have hl : l < n := by unfold l y; rw [pref_length]; exact hlt
  have hl0 : l ≠ 0 := by simp [l,y,pref_length]
  have hB : B.Nonempty := (productive_filter_iff A M n l hl R (some b)).mpr hw
  let P := (oracle A M n par).map fun t => t.1.1
  let D := completed A n h []
  have hp : SamplerInv A M n par D P := (oracle_history A M n par hk).toSamplerInv
  have hd (q) (hq : q ∈ R) : D (.mid l q) (some b) := by
    exact ⟨⟨(mem_schedule_iff A n l q).mpr ⟨hl,evalFrom_subset_layerStates A y hq⟩,
      by simp [labels,hl0]⟩,by simp⟩
  have h1 : 0 < 1-par.kappa := sub_pos.mpr hk.2
  have hlo (s) (hs : s ∈ P.support) (q) (hq : q ∈ B) :
      (1-par.kappa)/T.mass A M ≤ (s.node (.mid l q) (some b)).p := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hq
    have hpos := (edges_iff_mass A M n l hl q (some b)).mp he
    exact le_trans (div_le_div_of_nonneg_left h1.le hpos
      (suffixMass_mono A M (n-l) (Finset.singleton_subset_iff.mpr hm) (some b)))
      (hp.rates s hs _ _ (hd q hm) hpos).1
  let ρ := fun s : Rep Q ℝ Sym h => B.inf' hB fun q => (s.node (.mid l q) (some b)).p
  let K := fun s => onlineBatch A n par l R B s b (ρ s)
  let : Nonempty Q := ⟨A.start⟩
  choose! sel hsel using select_atom A M n l hl R b
  let f : PathMap Sym Q h := fun z => ⟨0,.mid l (sel z),some b⟩
  have hf : ValidPaths A M n T D f := by
    intro z hz
    obtain ⟨hq,_,hc,_⟩ := hsel z hz
    refine ⟨?_,hd _ hq⟩
    simp [OnPath,f,T,remaining,before,afterLabel,Constraint.evalFrom,hq,hc]
  apply witness_from_paths A M n par hk.2 hn T hw (by simp [T]) D P hp f hf
    (fun _ _ => rfl) ρ (fun s hs => Finset.le_inf' hB _ (hlo s hs)) K
    (fun s => finite_online _ _ _ _ _ _ _ _ _)
    (fun s hs => online_sound A M n par l hl R B (Finset.filter_subset _ _) b s (hp.sound s hs) _)
  · intro s hs F hF
    apply online_coordinates A M n par l R B b s hB
      (fun q hq => (div_pos h1 hw).trans_le (hlo s hs q hq)) sel F
    intro j hj
    obtain ⟨hq,hf,hc,he⟩ := hsel j.2 (hF j hj)
    exact ⟨Finset.mem_filter.mpr ⟨hq,he⟩,hf,hc.positive⟩
  · change _ = (matrixLaw A M n par x).map (fun v => v i b)
    rw [matrix_marginal]
    have he : (oracle A M n par).bind (fun t => cellLaw A M.toHMMParams n par y t.1.1 b) =
        P.bind (fun s => cellLaw A M.toHMMParams n par y s b) := by
      rw [show P = _ from rfl,PMF.bind_map]
      rfl
    rw [he]
    refine PMF.ext fun a => ?_
    rw [PMF.bind_apply,PMF.bind_apply]
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ P.support
    · have hf : ¬ s.fail = true := by simp [hp.live s hs]
      have hcell := cell_batch A M.toHMMParams n par y R s b hB
      simp only [cellLaw,ite_eq_right hf]
      exact congrArg (fun p : PMF ℝ => P s * p a) hcell.symm
    · have hz : P s = 0 := not_ne_iff.mp (fun h => hs ((PMF.mem_support_iff _ _).mpr h))
      simp [hz]

#print axioms query_witness
end
end NFALM.Analysis
