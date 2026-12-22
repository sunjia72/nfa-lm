import NFALM.Analysis.PreCost
import NFALM.Interface.CachedMembership

/-!
Precomputation using cached membership for canonical successor selection
and a row delta for the budget. The cache is represented extensionally by
its Boolean columns. We count tagged candidates before the random thinning.
-/
namespace NFALM.Analysis
open Program Interface
open scoped Classical
noncomputable section

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

/-- Consult the child cache for nonterminal suffixes. When the child is
the unique terminal state, its row is the all-accepting empty suffix. -/
def cacheSuccessor (A : Constraint Sym Q) (n l : ℕ) (q : Q) (a : Sym) (w : List Sym) :
    Option (UState Q) :=
  if l+1 < n then
    if l+1 + w.length = n then
      (cachedFirst (A.step q a) (cacheRow A w)).map (UState.mid (l+1))
    else none
  else if l+1 = n ∧ w = [] ∧ cacheRow A [a] q = true then some .final else none

omit [Fintype Sym] [DecidableEq Sym] in
theorem cacheSuccessor_eq (A : Constraint Sym Q) (n l : ℕ) (q : Q) (a : Sym) (w : List Sym) :
    cacheSuccessor A n l q a w = firstSucc A n l q a w := by
  rw [cacheSuccessor]
  split
  · rename_i hl
    split
    · rename_i hw
      exact (cached_firstSucc A n l q a w hl hw).symm
    · rename_i hw
      simp [firstSucc,hl,accepts,hw]
  · rename_i hl
    by_cases he : l+1 = n
    · cases w with
      | nil => simp [cached_terminal A n l q a he,he]
      | cons a w => simp [firstSucc,hl,accepts]
    · simp [firstSucc,Program.succ,hl,he]

def preCandidates (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h)) (r : ℕ) :=
  candidates (edges A M n l q b) (fun e => (s.node e.2.1 (some e.2.2)).S r)

def preProbes (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h)) : ℕ :=
  ∑ r ∈ Finset.range (p.ns*p.nt), (preCandidates A M n s l q b r).card

def cachedExpand (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (ρ : ℝ) :
    PMF (Batch Sym h) :=
  (List.range (p.ns*p.nt)).mapM fun r => do
    let kept ← pmfRandom.reduce (preCandidates A M n s l q b r) fun z =>
      ρ * M.psi z.1.1 b z.1.2.2 / (s.node z.1.2.1 (some z.1.2.2)).p
    pure ((kept.filter fun z =>
      cacheSuccessor A n l q z.1.1 z.2.1.tail = some z.1.2.1).image Prod.snd)

theorem cachedExpand_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (ρ : ℝ) :
    cachedExpand A M n p l q s b ρ = expand A M n p l q s b ρ := by
  simp only [cachedExpand,cacheSuccessor_eq]
  rfl

def cachedNode (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) : PMF (Node ℝ Sym h) :=
  if he : (edges A M n l q b).Nonempty then
    let ρ := commonRate A M n l q s b he
    (cachedExpand A M n p l q s b ρ).bind fun T =>
      finishNode p ρ T (tentative ρ (batchMedian p ρ T))
  else PMF.pure (s.node (.mid l q) b)

theorem cachedNode_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) :
    cachedNode A M n p l q s b = updateNode pmfRandom A M n p l q s b := by
  simp only [cachedNode,cachedExpand_eq,update_factor]

def cachedSample (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) : PMF (Rep Q ℝ Sym h) :=
  (labels h l).foldlM (fun t b => do
    let nd ← cachedNode A M n p l q t b
    pure { t with node := fun u b' => if u = .mid l q ∧ b' = b then nd else t.node u b' }) s

theorem cachedSample_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) :
    cachedSample A M n p l q s = estimateAndSample pmfRandom A M n p l q s := by
  simp only [cachedSample,cachedNode_eq,estimateAndSample]

/-- The productive edges form a subset of the full symbol, child state
and child hidden-label product, provided the parent is actually reachable. -/
theorem preEdge_subset (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n l : ℕ)
    (q : Q) (b : Option (Fin h)) (hl : l < n) (hq : q ∈ layerStates A l) :
    edges A M n l q b ⊆ Finset.univ ×ˢ (layer A n (l+1) ×ˢ Finset.univ) := by
  intro e he
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
  obtain ⟨u,hu,hb⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
  simp only [Finset.mem_product,Finset.mem_univ,true_and,and_true]
  unfold Program.succ at hu
  split at hu
  · rename_i hk
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    rw [layer,ite_eq_left hk,layerStates]
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
      ⟨q,hq,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ht⟩⟩)
  · rename_i hk
    have hend : l+1 = n := by omega
    split at hu <;> simp at hu
    subst u
    simp [layer,hend]

theorem preProbes_le (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h)) (hl : l < n)
    (hq : q ∈ layerStates A l) :
    preProbes A M n p s l q b ≤ Fintype.card Sym * layerRowCount A n p s (l+1) := by
  let f := fun r (e : Edge Sym Q h) => ((s.node e.2.1 (some e.2.2)).S r).card
  have h1 (r : ℕ) : (preCandidates A M n s l q b r).card ≤
      ∑ e ∈ Finset.univ ×ˢ (layer A n (l+1) ×ˢ Finset.univ), f r e := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset (preEdge_subset A M n l q b hl hq)))
    intro e _
    exact Finset.card_image_le
  refine (Finset.sum_le_sum (s := Finset.range (p.ns*p.nt)) (fun r _ => h1 r)).trans ?_
  rw [Finset.sum_comm,Finset.sum_product]
  have hf : List.finRange h = List.ofFn (fun i : Fin h => i) := by
    apply List.ext_getElem <;> simp
  simp [f,layerRowCount,rowCount,labels,hf,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Finset.sum_product]

/-- All hidden-label calls together examine at most h tagged copies per
symbol of each available child atom. The initial state uses only one label. -/
theorem preProbes_sum_le (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (hl : l < n)
    (hq : q ∈ layerStates A l) (hh : 0 < h) :
    ((labels h l).map (preProbes A M n p s l q)).sum ≤
      h * (Fintype.card Sym * layerRowCount A n p s (l+1)) := by
  have hc := preProbes_le A M n p s l q
  by_cases h0 : l = 0
  · simp only [labels,ite_eq_left h0,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact (hc none hl hq).trans (Nat.le_mul_of_pos_left _ hh)
  · have hf : List.finRange h = List.ofFn (fun i : Fin h => i) := by
      apply List.ext_getElem <;> simp
    simp only [labels,ite_eq_right h0,hf,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ => hc (some i) hl hq))

/-- Update the sample counter using only the scheduled row. Both scan
counts are computed on entry, before the row can trigger overflow. -/
def incrementalCacheScan (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ) :
    List (ℕ × Q) → Rep Q ℝ Sym h → ℕ → ℕ → PMF ((Rep Q ℝ Sym h × ℕ) × ℕ)
  | [], s, _, _ => PMF.pure ((s,0),0)
  | (l,q) :: xs, s, cursor, count =>
    let c := layerRowCount A n p s (l+1)
    let e := if l < cursor then c else 0
    (cachedSample A M n p l q s).bind fun t =>
      let count' := count + rowCount p t l (.mid l q) - rowCount p s l (.mid l q)
      if p.theta ≤ count' then PMF.pure (({ t with fail := true },c),e)
      else (incrementalCacheScan A M n p xs t l count').map fun v => ((v.1.1,c+v.1.2),e+v.2)

theorem incrementalCacheScan_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (p : Params ℝ) (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (cursor : ℕ)
    (valid : ∀ x ∈ xs, x.1 < n ∧ x.2 ∈ layerStates A x.1) :
    incrementalCacheScan A M n p xs s cursor (total A n p s) = cacheScan A M n p xs s cursor := by
  induction xs generalizing s cursor with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    obtain ⟨hl,hq⟩ := valid (l,q) (by simp)
    rw [incrementalCacheScan,cacheScan,cachedSample_eq]
    apply PMF.ext
    intro y
    rw [PMF.bind_apply,PMF.bind_apply]
    refine tsum_congr fun t => ?_
    by_cases ht : t ∈ (estimateAndSample pmfRandom A M n p l q s).support
    · have he := total_change A n l q p s t hl hq (estimate_local A M n l q p s t ht)
      have hc : total A n p s + rowCount p t l (.mid l q) - rowCount p s l (.mid l q) =
          total A n p t := by omega
      dsimp only
      rw [hc,ih t l (fun x hx => valid x (List.mem_cons_of_mem _ hx))]
    · have hz : estimateAndSample pmfRandom A M n p l q s t = 0 :=
        not_ne_iff.mp (fun hh => ht ((PMF.mem_support_iff _ _).mpr hh))
      simp only [hz,zero_mul]

def incrementalPrecompute (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  let p := thePar (h := h) A n ε δ
  ofFnM p.nu fun _ => incrementalCacheScan A M.toHMMParams n p (schedule A n) Rep.init n
    (total A n p (Rep.init (h := h)))

theorem incrementalPrecompute_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :
    incrementalPrecompute A M n ε δ = cachedPrecompute A M n ε δ := by
  have hv : ∀ x ∈ schedule A n, x.1 < n ∧ x.2 ∈ layerStates A x.1 := by
    rintro ⟨l,q⟩ hx
    exact (mem_schedule_iff A n l q).mp hx
  simp only [incrementalPrecompute,cachedPrecompute,
    incrementalCacheScan_eq A M.toHMMParams n _ (schedule A n) Rep.init n hv]

#print axioms cachedNode_eq
#print axioms preProbes_le
#print axioms preProbes_sum_le
#print axioms incrementalPrecompute_eq
end
end NFALM.Analysis
