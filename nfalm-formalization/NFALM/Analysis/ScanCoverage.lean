import NFALM.Analysis.Incremental

/-!
Measure the actual tagged candidate sets presented to the first reductions.
The state passed into each hidden-label update is the current state of the
fold. The measurement includes the last update when a core overflows.
-/
namespace NFALM.Analysis
open Program Interface
open scoped Classical
noncomputable section

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

def labelWrite (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h))
    (nd : Node ℝ Sym h) : Rep Q ℝ Sym h :=
  { s with node := fun u b' => if u = .mid l q ∧ b' = b then nd else s.node u b' }

/-- Writing a hidden label at l cannot affect any child tested by a
later hidden label of the same parent, since children live at l+1. -/
theorem preCandidates_write (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b c : Option (Fin h))
    (nd : Node ℝ Sym h) (r : ℕ) (hl : l < n) (hq : q ∈ layerStates A l) :
    preCandidates A M n (labelWrite s l q b nd) l q c r = preCandidates A M n s l q c r := by
  unfold preCandidates candidates
  apply Finset.biUnion_congr rfl
  intro e he
  have hu := (Finset.mem_product.mp (Finset.mem_product.mp (preEdge_subset A M n l q c hl hq he)).2).1
  have hne : e.2.1 ≠ .mid l q := by
    intro heq
    rw [heq] at hu
    have := layer_mid_index A n l (l+1) q hu
    omega
  simp [labelWrite,hne]

def probedLabels (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (p : Params ℝ) (l : ℕ) (q : Q) :
    List (Option (Fin h)) → Rep Q ℝ Sym h → PMF (Rep Q ℝ Sym h × ℕ)
  | [], s => PMF.pure (s,0)
  | b :: bs, s =>
    (cachedNode A M n p l q s b).bind fun nd =>
      (probedLabels A M n p l q bs (labelWrite s l q b nd)).map fun t =>
        (t.1,preProbes A M n p s l q b + t.2)

theorem probedLabels_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (p : Params ℝ) (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) :
    (probedLabels A M n p l q (labels h l) s).map Prod.fst = cachedSample A M n p l q s := by
  unfold cachedSample
  generalize labels h l = bs
  induction bs generalizing s with
  | nil => simp [probedLabels,PMF.pure_map,pmf_pure_eq]
  | cons b bs ih =>
    rw [probedLabels,PMF.map_bind,List.foldlM_cons]
    simp only [pmf_bind_eq,pmf_pure_eq,PMF.bind_bind,PMF.pure_bind,PMF.map_comp]
    congr 1
    funext nd
    exact ih _

/-- Even though the label fold writes new sample sets, the number of
candidate probes coincides exactly with evaluation on its initial table. -/
theorem probedLabels_exact (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (p : Params ℝ) (l : ℕ) (q : Q) (bs : List (Option (Fin h))) (s : Rep Q ℝ Sym h)
    (hl : l < n) (hq : q ∈ layerStates A l)
    (v : Rep Q ℝ Sym h × ℕ) (hv : v ∈ (probedLabels A M n p l q bs s).support) :
    v.2 = (bs.map (preProbes A M n p s l q)).sum := by
  induction bs generalizing s v with
  | nil =>
    simp [probedLabels] at hv
    subst v
    rfl
  | cons b bs ih =>
    rw [probedLabels,PMF.mem_support_bind_iff] at hv
    obtain ⟨nd,_,hv⟩ := hv
    rw [PMF.mem_support_map_iff] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    have he : preProbes A M n p (labelWrite s l q b nd) l q = preProbes A M n p s l q := by
      funext c
      simp only [preProbes,fun r => preCandidates_write A M n s l q b c nd r hl hq]
    simp only [List.map_cons,List.sum_cons,ih _ w hw,he]

theorem probedLabels_le (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (p : Params ℝ) (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h)
    (hl : l < n) (hq : q ∈ layerStates A l) (hh : 0 < h)
    (v : Rep Q ℝ Sym h × ℕ) (hv : v ∈ (probedLabels A M n p l q (labels h l) s).support) :
    v.2 ≤ Fintype.card Sym * h * layerRowCount A n p s (l+1) := by
  rw [probedLabels_exact A M n p l q _ s hl hq v hv,mul_comm (Fintype.card Sym),mul_assoc]
  exact preProbes_sum_le A M n p s l q hl hq hh

abbrev ProbeTrace (Q Sym : Type) (h : ℕ) := ((Rep Q ℝ Sym h × ℕ) × ℕ) × ℕ

def probedCacheScan (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ) :
    List (ℕ × Q) → Rep Q ℝ Sym h → ℕ → ℕ → PMF (ProbeTrace Q Sym h)
  | [], s, _, _ => PMF.pure (((s,0),0),0)
  | (l,q) :: xs, s, cursor, count =>
    let c := layerRowCount A n p s (l+1)
    let e := if l < cursor then c else 0
    (probedLabels A M n p l q (labels h l) s).bind fun t =>
      let count' := count + rowCount p t.1 l (.mid l q) - rowCount p s l (.mid l q)
      if p.theta ≤ count' then PMF.pure ((({ t.1 with fail := true },c),e),t.2)
      else (probedCacheScan A M n p xs t.1 l count').map fun v =>
        (((v.1.1.1,c+v.1.1.2),e+v.1.2),t.2+v.2)

theorem probedCacheScan_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (cursor count : ℕ) :
    (probedCacheScan A M n p xs s cursor count).map Prod.fst =
      incrementalCacheScan A M n p xs s cursor count := by
  induction xs generalizing s cursor count with
  | nil => simp [probedCacheScan,incrementalCacheScan,PMF.pure_map]
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [probedCacheScan,PMF.map_bind,incrementalCacheScan,← probedLabels_eq,PMF.bind_map]
    congr 1
    funext t
    dsimp only [Function.comp_apply]
    split
    · rw [PMF.pure_map]
    · rw [← ih,PMF.map_comp,PMF.map_comp]
      rfl

/-- This holds for each measured run, regardless of whether the
last call passed its budget test. -/
theorem probedCacheScan_le (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (p : Params ℝ) (hh : 0 < h)
    (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (cursor count : ℕ)
    (valid : ∀ x ∈ xs, x.1 < n ∧ x.2 ∈ layerStates A x.1)
    (v : ProbeTrace Q Sym h) (hv : v ∈ (probedCacheScan A M n p xs s cursor count).support) :
    v.2 ≤ Fintype.card Sym * h * v.1.1.2 := by
  induction xs generalizing s cursor count v with
  | nil =>
    simp [probedCacheScan] at hv
    subst v
    simp
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    obtain ⟨hl,hq⟩ := valid (l,q) (by simp)
    rw [probedCacheScan,PMF.mem_support_bind_iff] at hv
    obtain ⟨t,ht,hv⟩ := hv
    have hc := probedLabels_le A M n p l q s hl hq hh t ht
    dsimp only at hv
    split at hv
    · simp at hv
      subst v
      exact hc
    · rw [PMF.mem_support_map_iff] at hv
      obtain ⟨w,hw,rfl⟩ := hv
      have hw' := ih _ _ _ (fun x hx => valid x (List.mem_cons_of_mem _ hx)) w hw
      dsimp only
      rw [Nat.mul_add]
      exact Nat.add_le_add hc hw'

def probedPrecompute (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  let p := thePar (h := h) A n ε δ
  ofFnM p.nu fun _ => probedCacheScan A M.toHMMParams n p (schedule A n) Rep.init n
    (total A n p (Rep.init (h := h)))

theorem probedPrecompute_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :
    (probedPrecompute A M n ε δ).map (fun v j => (v j).1) =
      incrementalPrecompute A M n ε δ := by
  let p := thePar (h := h) A n ε δ
  have hm := ofFnM_map p.nu
    (fun _ => probedCacheScan A M.toHMMParams n p (schedule A n) Rep.init n
      (total A n p (Rep.init (h := h)))) (fun _ => Prod.fst)
  simp only [probedCacheScan_eq] at hm
  exact hm.symm

theorem probe_coverage (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) (hh : 0 < h)
    (v : Fin (thePar (h := h) A n ε δ).nu → ProbeTrace Q Sym h)
    (hv : v ∈ (probedPrecompute A M n ε δ).support) (j : Fin (thePar (h := h) A n ε δ).nu) :
    (v j).2 ≤ Fintype.card Sym * h * (v j).1.1.2 := by
  let p := thePar (h := h) A n ε δ
  have hm := marginal_support hv (fun v => v j) (ofFnM_marginal p.nu
    (fun _ => probedCacheScan A M.toHMMParams n p (schedule A n) Rep.init n
      (total A n p (Rep.init (h := h)))) j)
  apply probedCacheScan_le A M.toHMMParams n p hh _ _ _ _ _ _ hm
  rintro ⟨l,q⟩ hx
  exact (mem_schedule_iff A n l q).mp hx

/-- Every supported original state and both of its scan counts have a
measured witness. Every such witness satisfies the bound above. -/
theorem probe_witness (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (v : Fin (thePar (h := h) A n ε δ).nu → (Rep Q ℝ Sym h × ℕ) × ℕ) :
    v ∈ (incrementalPrecompute A M n ε δ).support ↔
    ∃ w ∈ (probedPrecompute A M n ε δ).support, (fun j => (w j).1) = v := by
  rw [← probedPrecompute_eq,PMF.mem_support_map_iff]

#print axioms probedLabels_exact
#print axioms probedPrecompute_eq
#print axioms probe_coverage
#print axioms probe_witness
end
end NFALM.Analysis
