import NFALM.Analysis.OnlineTransfer
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section
variable {α β : Type}

theorem finite_bind {P : PMF α} {f : α → PMF β} (hp : P.support.Finite)
    (hf : ∀ x, (f x).support.Finite) : (P.bind f).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion (fun x _ => hf x)

theorem finite_mapM (xs : List α) (f : α → PMF β)
    (hf : ∀ x, (f x).support.Finite) : (xs.mapM f).support.Finite := by
  induction xs with
  | nil => simp [pmf_pure_eq]
  | cons x xs ih =>
    rw [List.mapM_cons]
    simp only [pmf_bind_eq,pmf_pure_eq]
    exact finite_bind (hf x) fun _ => finite_bind ih fun _ => by simp

theorem finite_reduce [DecidableEq α] (S : Finset α) (p : α → ℝ) :
    (reduceLaw S p).support.Finite :=
  S.powerset.finite_toSet.subset fun _ h => Finset.mem_powerset.mpr (reduce_support S p h)

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem finite_expand (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (ρ : ℝ) :
    (expand A M n par l q s b ρ).support.Finite := by
  apply finite_mapM
  intro r
  simp only [pmf_bind_eq,pmf_pure_eq]
  apply finite_bind (finite_reduce _ _)
  simp

theorem finite_node (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) :
    (oracleNode A M n par l q s b).support.Finite := by
  unfold oracleNode
  split
  · apply finite_bind (finite_expand _ _ _ _ _ _ _ _ _)
    intro T
    rw [PMF.support_map]
    apply Set.Finite.image
    rw [finishNode,pmf_bind_eq]
    apply finite_bind
    · exact finite_mapM _ _ fun _ => finite_reduce _ _
    · simp [pmf_pure_eq]
  · simp

omit [Fintype Sym] in
theorem finite_online (A : Constraint Sym Q) (n : ℕ) (par : Params ℝ) (l : ℕ)
    (R B : Finset Q) (s : Rep Q ℝ Sym h) (b : Fin h) (ρ : ℝ) :
    (onlineBatch A n par l R B s b ρ).support.Finite := by
  apply finite_mapM
  intro r
  simp only [pmf_bind_eq,pmf_pure_eq]
  apply finite_bind (finite_reduce _ _)
  simp

def avg (P : PMF α) (hp : P.support.Finite) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ t ∈ hp.toFinset, (P t).toReal * f t
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum,mul_left_comm]

theorem ex_avg (P : PMF α) (hp : P.support.Finite) (f : α → ℝ)
    (hf : ∀ t ∈ P.support, 0 ≤ f t) :
    ex P (fun t => ENNReal.ofReal (f t)) = ENNReal.ofReal (avg P hp f) := by
  change _ = ENNReal.ofReal (∑ t ∈ hp.toFinset, (P t).toReal * f t)
  rw [ENNReal.ofReal_sum_of_nonneg (fun t ht => mul_nonneg ENNReal.toReal_nonneg
    (hf t (hp.mem_toFinset.mp ht)))]
  unfold ex
  rw [tsum_eq_sum (s := hp.toFinset)]
  · exact Finset.sum_congr rfl fun t _ => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top t)]
  · intro t ht
    have hz : P t = 0 := not_ne_iff.mp fun h => ht (hp.mem_toFinset.mpr
      ((PMF.mem_support_iff _ _).mpr h))
    simp [hz]

#print axioms ex_avg
#print axioms finite_node
end
end NFALM.Analysis
