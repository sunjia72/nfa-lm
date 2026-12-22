import NFALM.Analysis.CachedQuery

/-! Online charges in indexed operations. Each step scans the alphabet,
advances the NFA and HMM, and reserves one block per state, label and
batch index. The variable cost counts the actual tagged atoms and reserves
a reduction and at most m canonical probes for each. -/
namespace NFALM.Analysis
open Program
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

abbrev Runs (Q Sym : Type) (h : ℕ) (p : Params ℝ) := Fin p.nu → Rep Q ℝ Sym h

def tokenOps (m h : ℕ) : ℝ := (m:ℝ)^2 + (h:ℝ)^2

def blockOps (m h : ℕ) (p : Params ℝ) (r : ℕ) : ℝ :=
  (m:ℝ)*h*slots p + (m+1:ℝ)*r

def queryOps (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (v : Runs Q Sym h p) (u : Frontier Q h) :=
  tokenOps (Fintype.card Q) h + ∑ j, blockOps (Fintype.card Q) h p
    (probes A M n p (v j) u.depth u.reached (∑ b, u.masses b))

def stepOps (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (v : Runs Q Sym h p) (u : Frontier Q h) :=
  ∑ a, queryOps A M n p v (advance A M u a)

def layerOps (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ)
    (v : Runs Q Sym h p) (l : ℕ) :=
  (Fintype.card Sym:ℝ) * (tokenOps (Fintype.card Q) h +
    ∑ j, blockOps (Fintype.card Q) h p (liveRows A n p (v j) l))

def spent (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ)
    (v : Runs Q Sym h p) (l : ℕ) := ∑ i ∈ Finset.range l, layerOps A n p v (i+1)

omit [DecidableEq Sym] in
theorem spent_mono (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ)
    (v : Runs Q Sym h p) {i j : ℕ} (hij : i ≤ j) :
    spent A n p v i ≤ spent A n p v j := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
  intro k _ _
  unfold layerOps blockOps tokenOps slots
  positivity

theorem stepOps_le (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (v : Runs Q Sym h p) (x : List Sym) (hx : x.length < n) :
    stepOps A M n p v (frontier A M x) + spent A n p v x.length ≤
      spent A n p v (x.length+1) := by
  unfold spent
  rw [Finset.sum_range_succ,add_comm]
  apply add_le_add_right
  unfold layerOps stepOps
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  rw [advance_frontier,queryOps]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  simp only [frontier,List.length_append,List.length_singleton]
  have hr := evalFrom_subset_layerStates A (x ++ [a])
  rw [List.length_append,List.length_singleton] at hr
  have hu := probes_le A M n p (v j) (x.length+1) _ (∑ b, forward M.toHMMParams (x ++ [a]) b)
    (by omega) hx hr
  unfold blockOps
  gcongr

def onlineWork (a n m d : ℝ) (p : Params ℝ) (live : ℕ) :=
  a*n*m*d*slots p + a*(m+1)*live

omit [DecidableEq Sym] in
theorem spent_bound (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ)
    (v : Runs Q Sym h p) :
    spent A n p v n ≤ (Fintype.card Sym:ℝ)*n*tokenOps (Fintype.card Q) h +
      ∑ j, onlineWork (Fintype.card Sym) n (Fintype.card Q) h p
        (if (v j).fail then 0 else total A n p (v j)) := by
  unfold spent layerOps
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range n),
    mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  have hr : ∑ i ∈ Finset.range n, liveRows A n p (v j) (i+1) ≤
      if (v j).fail then 0 else total A n p (v j) := by
    rw [← liveRows_sum A n p (v j),Finset.sum_range_succ']
    omega
  unfold blockOps onlineWork
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,
    ← Nat.cast_sum]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hr) (by positivity)))
  exact le_of_eq (by ring)

#print axioms stepOps_le
#print axioms spent_bound
end
end NFALM.Analysis
