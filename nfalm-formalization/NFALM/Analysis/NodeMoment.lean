import NFALM.Analysis.SecondMoment

namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def branchHit (M : HMMParams ℝ Sym h) (b : Option (Fin h)) (r : ℕ)
    (j : Branch Sym Q h) (d : Node ℝ Sym h × Bool) :=
  scoreAtom M r b (tagged j).2 d.1

def oldHit (M : HMMParams ℝ Sym h) (s : Rep Q ℝ Sym h) (r : ℕ)
    (j : Branch Sym Q h) :=
  scoreAtom M r (some j.1.2.2) j.2 (childNode s j.1)

def legalBranch (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ) (q : Q)
    (b : Option (Fin h)) (j : Branch Sym Q h) : Prop :=
  j.1 ∈ edges A M.toHMMParams n l q b ∧
    firstSucc A n l q j.1.1 j.2.1 = some j.1.2.1 ∧
    0 < atomWeight M.toHMMParams (some j.1.2.2) j.2

theorem one_row_transfer (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (hE : (edges A M.toHMMParams n l q b).Nonempty) (r : Fin (par.ns * par.nt))
    (I : Finset (Branch Sym Q h)) (hi : ∀ j ∈ I, legalBranch A M n l q b j) :
    ex (oracleNode A M n par l q s b)
      (fun d => ∏ j ∈ I, branchHit M.toHMMParams b r j d) =
      ∏ j ∈ I, oldHit M.toHMMParams s r j := by
  let F := fun i => if i = r then I else ∅
  have ht := oracle_node_product A M n par hk l hl q s b hr hE F (by
    intro i j hj
    by_cases he : i = r
    · exact hi j (by simpa [F,he] using hj)
    · simp [F,he] at hj)
  have hone (g : Fin (par.ns * par.nt) → Branch Sym Q h → ℝ≥0∞) :
      (∏ i, ∏ j ∈ F i, g i j) = ∏ j ∈ I, g r j := by
    rw [Finset.prod_eq_single r]
    · simp [F]
    · intro i _ he; simp [F,he]
    · simp
  simp only [hone] at ht
  exact ht

omit [Fintype Sym] in
theorem scoreAtom_finite (M : HMMParams ℝ Sym h) (r : ℕ) (b : Option (Fin h))
    (z : Atom Sym h) (d : Node ℝ Sym h) : scoreAtom M r b z d ≠ ∞ := by
  unfold scoreAtom normalizedHit
  split <;> finiteness

theorem branch_cap (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (r : ℕ) (j : Branch Sym Q h) (hj : legalBranch A M n l q b j)
    (d : Node ℝ Sym h × Bool) (hd : d ∈ (oracleNode A M n par l q s b).support) :
    branchHit M.toHMMParams b r j d ≤ ENNReal.ofReal
      (suffixMass A M (n-l) {q} b / ((1-par.kappa) * atomWeight M.toHMMParams b (tagged j).2)) := by
  have hw := (edges_iff_mass A M n l hl q b).mp ⟨_,hj.1⟩
  have hlow := ((oracle_node_invariant A M n par hk l hl q s b hr d hd).1 hw).1
  have hz : 0 < atomWeight M.toHMMParams b (tagged j).2 := by
    simpa [atomWeight,tagged,prependAtom,HMMParams.pathWeight] using
      mul_pos (productive_edge A M n l q b j.1 hj.1).1 hj.2.2
  unfold branchHit scoreAtom normalizedHit
  split
  · apply ENNReal.ofReal_le_ofReal
    have h1 := sub_pos.mpr hk.2
    have hp := (div_pos h1 hw).trans_le hlow
    rw [← one_div,div_le_div_iff₀ (mul_pos hp hz) (mul_pos h1 hz)]
    rw [one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hw).mp hlow) hz.le
  · exact zero_le

theorem weighted_node_variance (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (hE : (edges A M.toHMMParams n l q b).Nonempty) (r : Fin (par.ns * par.nt))
    (I : Finset (Branch Sym Q h)) (hi : ∀ j ∈ I, legalBranch A M n l q b j)
    (w : Branch Sym Q h → ℝ) (hw : ∀ j, 0 ≤ w j) (c : ℝ) (hc : 0 ≤ c) :
    ex (oracleNode A M n par l q s b) (fun d => ENNReal.ofReal
      (((∑ j ∈ I, w j * (branchHit M.toHMMParams b r j d).toReal) - c)^2)) ≤
      ENNReal.ofReal (((∑ j ∈ I, w j * (oldHit M.toHMMParams s r j).toReal) - c)^2) +
      ∑ j ∈ I, ENNReal.ofReal (w j)^2 * ENNReal.ofReal
        (suffixMass A M (n-l) {q} b / ((1-par.kappa) * atomWeight M.toHMMParams b (tagged j).2)) *
        oldHit M.toHMMParams s r j := by
  let X := branchHit M.toHMMParams b r.val (Q := Q)
  let μ := oldHit M.toHMMParams s r.val
  have hx (j) (d) : ENNReal.ofReal (X j d).toReal = X j d :=
    ENNReal.ofReal_toReal (scoreAtom_finite _ _ _ _ _)
  have hm (j) : ENNReal.ofReal (μ j).toReal = μ j :=
    ENNReal.ofReal_toReal (scoreAtom_finite _ _ _ _ _)
  have he := weighted_center (oracleNode A M n par l q s b) I
    (fun j d => (X j d).toReal) (fun j => (μ j).toReal) w
    (fun j => ENNReal.ofReal (suffixMass A M (n-l) {q} b /
      ((1-par.kappa) * atomWeight M.toHMMParams b (tagged j).2))) c hc
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg) hw
  simp only [hx,hm] at he
  apply he
  · intro j hj
    exact single_node A M n par hk r l hl q b j.1 j.2 (hi j hj).1
      (hi j hj).2.1 (hi j hj).2.2 s hr
  · exact fun j hj => branch_cap A M n par hk l hl q s b hr r j (hi j hj)
  · intro i hI j hJ hne
    have hsub : ({i,j} : Finset _) ⊆ I := Finset.insert_subset hI (Finset.singleton_subset_iff.mpr hJ)
    simpa [X,μ,hne] using one_row_transfer A M n par hk l hl q s b hr hE r {i,j}
      (fun j hj => hi j (hsub hj))

#print axioms weighted_node_variance
end
end NFALM.Analysis
