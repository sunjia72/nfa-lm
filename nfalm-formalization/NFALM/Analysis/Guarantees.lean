import NFALM.Analysis.Proportional
import NFALM.Analysis.Runtime

/-! Link the probability and work claims to one decoder. -/
namespace NFALM
open Analysis Program PaperAudit
open scoped Classical ENNReal
noncomputable section
variable {Sym : Type} [Fintype Sym]

theorem trajectory_support (p : Kernel Sym) (k : ℕ) (x y : List Sym)
    (hy : y ∈ (trajectory p k x).support) : y.length = x.length + k := by
  induction k generalizing x with
  | zero =>
    simp [trajectory] at hy
    simp [hy]
  | succ k ih =>
    rw [trajectory,PMF.mem_support_bind_iff] at hy
    obtain ⟨a,_,ha⟩ := hy
    rw [ih _ ha,List.length_append,List.length_singleton]
    omega

theorem trajectory_word (p : Kernel Sym) (n : ℕ) (y : List Sym)
    (hy : y ∈ (trajectory p n []).support) :
    ∃ x : Fin n → Sym, List.ofFn x = y ∧ p.law n x ≠ 0 := by
  have hl : y.length = n := by simpa using trajectory_support p n [] y hy
  subst n
  refine ⟨y.get,List.ofFn_get _,?_⟩
  intro hz
  apply (PMF.mem_support_iff _ _).mp hy
  have he := trajectory_apply p y.length y.get
  rwa [List.ofFn_get,hz,ENNReal.ofReal_zero] at he

variable {Q : Type} [LinearOrder Sym] [LinearOrder Q] [Fintype Q] {h : ℕ}

/-- All supported outputs of the adaptive generation loop satisfy the
constraint, including runs with inaccurate scores or an early fallback. -/
theorem generate_accepts (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hL : (A.lang n).Nonempty) (ε δ : ℝ)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (p : Kernel Sym)
    (y : List Sym)
    (hy : y ∈ (generate pmfRandom (proportional p) Real.log A M.toHMMParams n ε δ (lmOf p)).support) :
    y ∈ A.lang n := by
  rw [generate_trajectory A M n hL ε δ hd p,PMF.mem_support_bind_iff] at hy
  obtain ⟨t,ht,hy⟩ := hy
  obtain ⟨x,rfl,hx⟩ := trajectory_word _ _ _ hy
  rw [programScores_eq,PMF.mem_support_map_iff] at ht
  obtain ⟨v,hv,rfl⟩ := ht
  rw [lookup_output] at hx
  exact fixed_acceptance A M p n hL ε δ hd v hv x hx

#print axioms generate_accepts
end
end NFALM
