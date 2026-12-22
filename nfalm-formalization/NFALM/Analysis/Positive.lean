import NFALM.Analysis.Integrated
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section

theorem median_property (L : List ℝ) (p : ℝ → Prop) (h0 : p 0)
    (h : ∀ v ∈ L, p v) : p (median L) := by
  let s := L.mergeSort (fun a b => decide (a ≤ b))
  let i := (L.length - 1) / 2
  change p (s.getD i 0)
  rw [List.getD]
  cases he : s[i]? with
  | none => exact h0
  | some x =>
    exact h x ((List.mergeSort_perm L _).mem_iff.mp (List.mem_of_getElem? he))

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def ratesNN (s : Rep Q ℝ Sym h) := ∀ u b, 0 ≤ (s.node u b).p

theorem batch_nn (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) (hr : 0 ≤ ρ) :
    0 ≤ batchMedian par ρ T := by
  refine median_property _ (fun x => 0 ≤ x) le_rfl ?_
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hr)

theorem rate_update (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h) (hs : ratesNN s)
    (d : Node ℝ Sym h) (hd : d ∈ (updateNode pmfRandom A M.toHMMParams n par l q s b).support) :
    0 ≤ d.p := by
  rw [update_factor] at hd
  split at hd
  · rename_i he
    have hr : 0 ≤ commonRate A M.toHMMParams n l q s b he := by
      apply Finset.le_inf'
      exact fun e _ => div_nonneg (hs _ _) (psi_nonneg M _ _ _)
    obtain ⟨T,_,hT⟩ := (PMF.mem_support_bind_iff _ _ _).mp hd
    rw [finish_rate _ _ _ _ d hT]
    unfold tentative
    split
    · exact hr
    · exact le_min hr (inv_nonneg.mpr (batch_nn _ _ _ hr))
  · simp at hd
    subst d
    exact hs _ _

theorem rate_row (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (hs : ratesNN s)
    (t : Rep Q ℝ Sym h) (ht : t ∈ (estimateAndSample pmfRandom A M.toHMMParams n par l q s).support) :
    ratesNN t := by
  unfold estimateAndSample at ht
  generalize labels h l = bs at ht
  induction bs generalizing s with
  | nil =>
    simp [pmf_pure_eq] at ht
    subst t; exact hs
  | cons b bs ih =>
    rw [List.foldlM_cons,pmf_bind_eq,PMF.mem_support_bind_iff] at ht
    obtain ⟨v,hv,hv'⟩ := ht
    apply ih v _ hv'
    rw [pmf_bind_eq,PMF.mem_support_bind_iff] at hv
    obtain ⟨d,hd,hv⟩ := hv
    simp [pmf_pure_eq] at hv
    subst v
    intro u c
    dsimp only
    split
    · exact rate_update A M n par l q b s hs d hd
    · exact hs _ _

theorem rate_run (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (hs : ratesNN s)
    (t : Rep Q ℝ Sym h) (ht : t ∈ (runRep pmfRandom A M.toHMMParams n par todo s).support) :
    ratesNN t := by
  induction todo generalizing s with
  | nil => simp [runRep,pmf_pure_eq] at ht; subst t; exact hs
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [runRep,pmf_bind_eq,PMF.mem_support_bind_iff] at ht
    obtain ⟨v,hv,ht⟩ := ht
    have hh := rate_row A M n par l q s hs v hv
    split at ht
    · simp [pmf_pure_eq] at ht
      subst t; exact hh
    · exact ih _ hh ht

theorem marginal_support {α β : Type} {P : PMF α} {Q : PMF β} {a : α}
    (ha : a ∈ P.support) (f : α → β) (he : P.map f = Q) : f a ∈ Q.support := by
  rw [← he,PMF.mem_support_map_iff]
  exact ⟨a,ha,rfl⟩

theorem scores_valid (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) (hs : ratesNN s) (y : List Sym) (hy : y ≠ []) (hl : y.length < n)
    (u : ℝ) (hu : u ∈ (queryDraw A M n par s y).support) :
    0 ≤ u ∧ (completionProb A M n y = 0 → u = 0) := by
  rw [queryDraw,estimate_factor,PMF.mem_support_map_iff] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  have hb (b : Fin h) := marginal_support hv (fun z => z b)
    (ofFnM_marginal h (cellLaw A M.toHMMParams n par y s) b)
  constructor
  · apply Finset.sum_nonneg
    intro b _
    apply mul_nonneg (posterior_nonneg M _ _)
    have ht := hb b
    unfold cellLaw at ht
    split at ht
    · simp at ht; exact ht.ge
    unfold cell at ht
    dsimp only at ht
    split at ht
    · rw [pmf_bind_eq,PMF.mem_support_bind_iff] at ht
      obtain ⟨T,_,ht⟩ := ht
      rw [pmf_pure_eq,PMF.support_pure,Set.mem_singleton_iff] at ht
      rw [ht]
      exact batch_nn par _ T (Finset.le_inf' _ _ fun _ _ => hs _ _)
    · simp at ht; exact ht.ge
  · intro hw
    rw [completion_posterior A M n _ hy hl] at hw
    apply Finset.sum_eq_zero
    intro b hmem
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (posterior_nonneg M y i) (suffixMass_nonneg A M (n-y.length)
        (A.evalFrom {A.start} y) (some i)))).mp hw b hmem
    rcases mul_eq_zero.mp he with hz|hz
    · exact mul_eq_zero_of_left hz _
    · have ht := hb b
      rw [cell_zero A M n par y s b hl (not_lt.mpr hz.le)] at ht
      simp at ht
      exact mul_eq_zero_of_right _ ht

theorem core_valid (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (t : Table Sym n) (ht : t ∈ (core A M n ε δ).support)
    (i : Address Sym n) (hi : i.1.val+1 < n) :
    0 ≤ t i ∧ (completionProb A M n (asWord i) = 0 → t i = 0) := by
  rw [core,PMF.mem_support_bind_iff] at ht
  obtain ⟨s,hs,ht⟩ := ht
  let par := thePar (h := h) A n ε δ
  have hr : ratesNN s := rate_run A M n par _ Rep.init (by
    intro u b
    cases u <;> cases b <;> simp [Rep.init,Node.default,Node.terminal]) s hs
  exact scores_valid A M n par s hr (asWord i) (by simp [asWord])
    (by simpa [asWord] using hi) _ (marginal_support ht (fun v => v i) (table_marginal A M n par s i))

#print axioms core_valid
end
end NFALM.Analysis
