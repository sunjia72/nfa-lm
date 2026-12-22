import NFALM.Analysis.StateEstimates
import NFALM.Analysis.EmptyLanguage

namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section

theorem ofFnM_marginal {α : Type} (n : ℕ) (f : Fin n → PMF α) (i : Fin n) :
    (ofFnM n f).map (fun v => v i) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [ofFnM_succ_pmf, PMF.map_bind]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [PMF.map_comp, Function.comp_def, Fin.cons_zero]
      refine Eq.trans ?_ (PMF.bind_pure (f 0))
      congr 1; funext a; exact PMF.map_const _ _
    · simp only [PMF.map_comp, Function.comp_def, Fin.cons_succ]
      rw [PMF.bind_const]
      exact ih _ j

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

/-- A single hidden-state estimate before multiplying by its posterior weight. -/
def cell (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (par : Params ℝ)
    (x : List Sym) (R : Finset Q) (s : Rep Q ℝ Sym h) (b : Fin h) : PMF ℝ :=
  let l := x.length
  let Rb := R.filter fun q => (edges A M n l q (some b)).Nonempty
  if hR : Rb.Nonempty then
    let pq : Q → ℝ := fun q => (s.node (.mid l q) (some b)).p
    let ρR := Rb.inf' hR pq
    do
      let St ← (List.range (par.ns * par.nt)).mapM fun r => do
        let cand : Finset (Q × Atom Sym h) :=
          Rb.biUnion fun q => ((s.node (.mid l q) (some b)).S r).image fun z => (q,z)
        let kept ← pmfRandom.reduce cand fun qz => ρR / pq qz.1
        pure ((kept.filter fun qz => firstIn A n l R qz.2.1 = some qz.1).image Prod.snd)
      pure (median (blockMeans (fun r => (St.getD r ∅).card) par.ns par.nt ρR))
  else PMF.pure 0

def cellLaw (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (par : Params ℝ)
    (x : List Sym) (s : Rep Q ℝ Sym h) (b : Fin h) : PMF ℝ :=
  if s.fail then PMF.pure 0 else cell A M n par x (A.evalFrom {A.start} x) s b

def combine (M : HMMParams ℝ Sym h) (x : List Sym) (z : Fin h → ℝ) :=
  ∑ b, posterior M x b * z b

theorem estimate_factor (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (x : List Sym) (s : Rep Q ℝ Sym h) :
    estimateRep pmfRandom A M n par x (A.evalFrom {A.start} x) s =
      (ofFnM h (cellLaw A M n par x s)).map (combine M x) := by
  have hf : List.finRange h = List.ofFn (fun i : Fin h => i) := by apply List.ext_getElem <;> simp
  have hs : combine M x = (fun v =>
      (List.ofFn (fun i => posterior M x i * v i)).sum) := by
    funext v
    simp [combine, List.sum_ofFn]
  by_cases hfail : s.fail = true
  · have hz : cellLaw A M n par x s = fun _ => PMF.pure (0:ℝ) := by
      funext b; simp [cellLaw,hfail]
    rw [hz, ofFnM_pure h (fun _ => 0), PMF.pure_map]
    simp [estimateRep,hfail,pmf_pure_eq,combine]
  let R := A.evalFrom {A.start} x
  let g := fun b => (cellLaw A M n par x s b).map (fun z => posterior M x b * z)
  have he : estimateRep pmfRandom A M n par x R s =
      ((List.finRange h).mapM g).map List.sum := by
    unfold estimateRep
    rw [ite_eq_right hfail]
    dsimp only
    rw [pmf_bind_eq, map_eq_bind]
    congr 1
    congr 1
    funext b
    unfold g cellLaw cell
    rw [ite_eq_right hfail]
    dsimp only
    split
    · simp only [pmf_bind_eq, pmf_pure_eq, PMF.map_bind, PMF.pure_map]
      rfl
    · simp [PMF.pure_map, pmf_pure_eq]
  rw [he,hf,mapM_ofFn_pmf, PMF.map_comp]
  unfold g
  rw [ofFnM_map h (cellLaw A M n par x s) (fun b z => posterior M x b * z), PMF.map_comp,hs]
  rfl

theorem cell_zero (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (x : List Sym) (s : Rep Q ℝ Sym h) (b : Fin h) (hl : x.length < n)
    (hw : ¬ 0 < suffixMass A M (n-x.length) (A.evalFrom {A.start} x) (some b)) :
    cellLaw A M.toHMMParams n par x s b = PMF.pure 0 := by
  have hn := mt (productive_filter_iff A M n _ hl (A.evalFrom {A.start} x) (some b)).mp hw
  simp [cellLaw,cell,hn]

def pref {n : ℕ} (x : Fin n → Sym) (i : Fin n) := (List.ofFn x).take (i.val+1)

theorem pref_length {n : ℕ} (x : Fin n → Sym) (i : Fin n) : (pref x i).length = i.val+1 := by
  simp only [pref, List.length_take, List.length_ofFn]; omega

def massAt (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (x : Fin n → Sym)
    (i : Fin n) (b : Fin h) : ℝ :=
  suffixMass A M (n-(pref x i).length) (A.evalFrom {A.start} (pref x i)) (some b)

def queryIndex (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (x : Fin n → Sym) :=
  (Finset.univ : Finset (Fin n × Fin h)).filter fun ib =>
    ib.1.val+1 < n ∧ 0 < massAt A M n x ib.1 ib.2

theorem queryIndex_card (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (x : Fin n → Sym) :
    (queryIndex A M n x).card ≤ h * cardQu A n := by
  refine le_trans (Finset.card_le_card_of_injOn (fun ib => (ib.1.val+1,ib.2)) ?_ ?_)
    (queryPairs_card_le A n h)
  · rintro ⟨i,b⟩ hi
    obtain ⟨_,hlt,hpos⟩ := Finset.mem_filter.mp hi
    obtain ⟨q,hq,_⟩ := (suffixMass_pos_iff A M _ _ _).mp hpos
    have hm := evalFrom_subset_layerStates A (pref x i) hq
    rw [pref_length] at hm
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_lt hlt), Nat.succ_pos _, hlt, ⟨q,hm⟩⟩, Finset.mem_univ _⟩
  · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ he
    simp only [Prod.mk.injEq,Nat.add_right_cancel_iff,Fin.val_inj] at he
    exact Prod.ext he.1 he.2

def matrixLaw (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (x : Fin n → Sym) : PMF (Fin n → Fin h → ℝ) :=
  (oracle A M n par).bind fun ω =>
    ofFnM n fun i => ofFnM h (cellLaw A M.toHMMParams n par (pref x i) ω.1.1)

theorem matrix_marginal (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (x : Fin n → Sym) (i : Fin n) (b : Fin h) :
    (matrixLaw A M n par x).map (fun v => v i b) =
      (oracle A M n par).bind fun ω => cellLaw A M.toHMMParams n par (pref x i) ω.1.1 b := by
  rw [matrixLaw, PMF.map_bind]
  congr 1
  funext ω
  let f := fun j => ofFnM h (cellLaw A M.toHMMParams n par (pref x j) ω.1.1)
  have he := congrArg (PMF.map (fun z : Fin h → ℝ => z b)) (ofFnM_marginal n f i)
  rw [PMF.map_comp] at he
  exact he.trans (ofFnM_marginal h _ b)

theorem zero_on_support (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (x : Fin n → Sym) (i : Fin n) (b : Fin h) (hl : i.val+1 < n)
    (hz : ¬ 0 < massAt A M n x i b) (v : Fin n → Fin h → ℝ)
    (hv : v ∈ (matrixLaw A M n par x).support) : v i b = 0 := by
  have he : (matrixLaw A M n par x).map (fun v => v i b) = PMF.pure 0 := by
    rw [matrix_marginal]
    have hlen : (pref x i).length < n := by rwa [pref_length]
    simp_rw [fun s => cell_zero A M n par (pref x i) s b hlen hz]
    exact PMF.bind_const _ _
  have hm : v i b ∈ ((matrixLaw A M n par x).map (fun v => v i b)).support := by
    rw [map_eq_bind, PMF.mem_support_bind_iff]
    exact ⟨v,hv,by simp⟩
  simpa [he] using hm

theorem within_combined (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (x : Fin n → Sym)
    (i : Fin n) (hl : i.val+1 < n) (κ : ℝ) (z : Fin h → ℝ)
    (hz : ∀ b, within κ (massAt A M n x i b) (z b)) :
    within κ (completionProb A M n (pref x i)) (combine M.toHMMParams (pref x i) z) := by
  have hlen : (pref x i).length < n := by rwa [pref_length]
  have hne : pref x i ≠ [] := by
    intro he
    have := pref_length x i
    rw [he,List.length_nil] at this
    omega
  rw [completion_posterior A M n _ hne hlen]
  unfold within combine
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  constructor
  · refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (posterior_nonneg M _ _)
    exact (div_eq_mul_inv _ _).symm.le.trans (hz b).1
  · refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (posterior_nonneg M _ _)
    exact (hz b).2.trans_eq (div_eq_mul_inv _ _)

def QueryMoments (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (x : Fin n → Sym) : Prop :=
  ∀ z ∈ queryIndex A M n x, MomentWitness (matrixLaw A M n par x) n par
    (massAt A M n x z.1 z.2) (fun v => v z.1 z.2)

theorem query_matrix_bound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (x : Fin n → Sym) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hh : 0 < h)
    (hm : QueryMoments A M n (params Real.log ε δ n h (cardQu A n)) x) :
    let par := params Real.log ε δ n h (cardQu A n)
    (matrixLaw A M n par x).toOuterMeasure
      {v | ∃ i : Fin n, i.val+1 < n ∧ ¬ within par.kappa (completionProb A M n (pref x i))
        (combine M.toHMMParams (pref x i) (v i))} ≤ ENNReal.ofReal (1/16) := by
  intro par
  let E := fun z : Fin n × Fin h => {v : Fin n → Fin h → ℝ |
    ¬ within par.kappa (massAt A M n x z.1 z.2) (v z.1 z.2)}
  refine le_trans (pmf_mono_support _ ?_) (budget_union _ _ _ (queryIndex_card A M n x) E ?_)
  · rintro v hv ⟨i,hl,hbad⟩
    by_contra hn
    apply hbad
    apply within_combined A M n x i hl
    intro b
    by_cases hp : 0 < massAt A M n x i b
    · by_contra hf
      exact hn (Set.mem_iUnion.mpr ⟨(i,b), Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hp⟩,hf⟩⟩)
    · have hz : massAt A M n x i b = 0 :=
        le_antisymm (le_of_not_gt hp) (suffixMass_nonneg A M _ _ _)
      simp [within,hz,zero_on_support A M n par x i b hl hp v hv]
  · intro z hz
    obtain ⟨D,hd,hF⟩ := hm z hz
    let W := massAt A M n x z.1 z.2
    have hw : 0 < W := (Finset.mem_filter.mp hz).2.2
    have hq : 0 < cardQu A n := by
      unfold cardQu
      rw [Finset.sum_range_succ]
      simp [layer]
    have heq := congrArg (fun p : PMF ℝ => p.toOuterMeasure {w | ¬ within par.kappa W w}) hd
    simp only [PMF.toOuterMeasure_map_apply] at heq
    exact heq.symm.le.trans
      (median_tail_of_moments D n h (cardQu A n) ε δ W he hw (Nat.mul_pos hh hq) id hF)

#print axioms query_matrix_bound
end
end NFALM.Analysis
