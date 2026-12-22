import NFALM.Analysis.Complexity
import NFALM.Interface.CachedMembership

/-! Operation count for the online calls. Charge a reduction and a scan
of the state order for each tagged atom presented for thinning. Filtering
unsuccessful coins before the scan can only lower the charge. -/
namespace NFALM.Analysis
open Program Interface
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

def productiveSet (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (R : Finset Q) (b : Fin h) :=
  R.filter fun q => (edges A M.toHMMParams n l q (some b)).Nonempty

def queryCandidates (s : Rep Q ℝ Sym h) (l : ℕ) (b : Fin h) (B : Finset Q) (r : ℕ) :=
  B.biUnion fun q => ((s.node (.mid l q) (some b)).S r).image fun z => (q,z)

/-- The cardinalities of the actual input sets to the online reductions.
Failed repetitions and queries that return immediately do no thinning. -/
def probes (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (R : Finset Q) (z : ℝ) : ℕ :=
  if s.fail ∨ l = n ∨ z = 0 then 0 else
  ∑ b : Fin h, ∑ r ∈ Finset.range (p.ns*p.nt),
    (queryCandidates s l b (productiveSet A M n l R b) r).card

def liveRows (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) : ℕ :=
  if s.fail then 0 else layerRowCount A n p s l

omit [DecidableEq Sym] in
theorem rows_mid (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ) (s : Rep Q ℝ Sym h)
    (l : ℕ) (hl : 0 < l) (hn : l < n) :
    layerRowCount A n p s l =
      ∑ q ∈ layerStates A l, ∑ b : Fin h, ∑ r ∈ Finset.range (p.ns*p.nt),
        ((s.node (.mid l q) (some b)).S r).card := by
  rw [layerRowCount,layer,ite_eq_left hn, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro q _
    have hf : List.finRange h = List.ofFn (fun i : Fin h => i) := by
      apply List.ext_getElem <;> simp
    simp [rowCount,labels,hl.ne',hf,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  · exact fun _ _ _ _ he => (UState.mid.inj he).2

theorem probes_le (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (s : Rep Q ℝ Sym h) (l : ℕ) (R : Finset Q) (z : ℝ)
    (hl : 0 < l) (hn : l ≤ n) (hr : R ⊆ layerStates A l) :
    probes A M n p s l R z ≤ liveRows A n p s l := by
  unfold probes
  split
  · exact Nat.zero_le _
  rename_i ht
  push Not at ht
  rw [liveRows,ite_eq_right ht.1, rows_mid A n p s l hl (lt_of_le_of_ne hn ht.2.1),
    Finset.sum_comm (s := layerStates A l)]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.sum_comm (s := layerStates A l)]
  apply Finset.sum_le_sum
  intro r _
  have hb : productiveSet A M n l R b ⊆ layerStates A l :=
    (Finset.filter_subset _ _).trans hr
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset hb))
  intro q _
  exact Finset.card_image_le

omit [DecidableEq Sym] in
theorem liveRows_sum (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ) (s : Rep Q ℝ Sym h) :
    ∑ l ∈ Finset.range (n+1), liveRows A n p s l =
      if s.fail then 0 else total A n p s := by
  cases hf : s.fail <;> simp [liveRows,hf,layerRowCount,total,rowCount]

#print axioms probes_le
end
end NFALM.Analysis
