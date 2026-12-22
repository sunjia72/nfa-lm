import NFALM.Analysis.Amplification

/-! Relate the executable budget check to the uninterrupted experiment used
by the paper. The auxiliary experiment retains the maximum observed sample
count, so the comparison itself needs no monotonicity assumption. -/
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical

theorem ex_mono {α : Type} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a, f a ≤ g a) : ex p f ≤ ex p g :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le

theorem ex_add {α : Type} (p : PMF α) (f g : α → ℝ≥0∞) :
    ex p (fun a => f a + g a) = ex p f + ex p g := by
  simp only [ex, mul_add, ENNReal.tsum_add]

@[simp] theorem ex_constant {α : Type} (p : PMF α) (c : ℝ≥0∞) :
    ex p (fun _ => c) = c := by rw [ex, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

noncomputable def flag {α : Type} (E : Set α) (a : α) : ℝ≥0∞ := if a ∈ E then 1 else 0

theorem ex_flag {α : Type} (p : PMF α) (E : Set α) : ex p (flag E) = p.toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun a => by by_cases h : a ∈ E <;> simp [flag, Set.indicator, h]

theorem probability_le_one {α : Type} (p : PMF α) (E : Set α) : p.toOuterMeasure E ≤ 1 := by
  rw [← ex_flag]
  exact (ex_mono p (g := fun _ => 1) fun a => by unfold flag; split <;> simp).trans_eq (ex_constant p 1)

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

noncomputable def uninterrupted (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (par : Params ℝ) : List (ℕ × Q) → Rep Q ℝ Sym h → PMF (Rep Q ℝ Sym h × ℕ)
  | [], s => PMF.pure (s,0)
  | (l,q) :: tail, s =>
      (estimateAndSample pmfRandom A M n par l q s).bind fun t =>
        (uninterrupted A M n par tail t).map fun u => (u.1, max (total A n par t) u.2)

/-- Upper bound an arbitrary loss in [0,1] by charging a unit loss whenever
the uninterrupted experiment would cross the budget. -/
theorem stopped_loss_le (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (par : Params ℝ) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (loss : Rep Q ℝ Sym h → ℝ≥0∞) (hl : ∀ t, loss t ≤ 1) :
    ex (runRep pmfRandom A M n par todo s) loss ≤
    ex (uninterrupted A M n par todo s) (fun u => if par.theta ≤ u.2 then 1 else loss u.1) := by
  induction todo generalizing s with
  | nil =>
    rw [uninterrupted, runRep, pmf_pure_eq, ex_pure, ex_pure]
    split <;> simp [hl]
  | cons x tail ih =>
    obtain ⟨l,q⟩ := x
    rw [uninterrupted, runRep, pmf_bind_eq, ex_bind, ex_bind]
    apply ex_mono
    intro t
    rw [ex_map]
    by_cases hb : par.theta ≤ total A n par t
    · simp only [hb, ite_true, pmf_pure_eq, ex_pure, le_max_iff, true_or]
      simpa using hl {t with fail := true}
    · simp only [le_max_iff, hb, false_or]
      exact ih t

/-- Split the error into a bad state, overflow with good states, and the
query loss when both checks pass. -/
theorem stopped_loss_split (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (par : Params ℝ) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (loss : Rep Q ℝ Sym h → ℝ≥0∞) (hl : ∀ t, loss t ≤ 1) (bad : Set (Rep Q ℝ Sym h)) :
    let P := uninterrupted A M n par todo s
    ex (runRep pmfRandom A M n par todo s) loss ≤
      P.toOuterMeasure {u | u.1 ∈ bad} +
      P.toOuterMeasure {u | u.1 ∉ bad ∧ par.theta ≤ u.2} +
      ex P (fun u => if u.1 ∉ bad ∧ u.2 < par.theta then loss u.1 else 0) := by
  intro P
  refine (stopped_loss_le A M n par todo s loss hl).trans ?_
  rw [← ex_flag, ← ex_flag, ← ex_add, ← ex_add]
  apply ex_mono
  intro u
  by_cases hb : u.1 ∈ bad <;> by_cases hc : par.theta ≤ u.2 <;>
    simp [flag, hb, hc, lt_iff_not_ge, hl]

/-- Markov step of Lemma 2 with the actual integer threshold. -/
theorem overflow_of_expectation {Ω : Type} (P : PMF Ω) (bad : Set Ω)
    (peak : Ω → ℕ) (θ : ℕ) (budget : ℝ) (hb : 0 < budget)
    (ht : 16 * budget ≤ θ)
    (he : ex P (fun ω => if ω ∈ bad then 0 else (peak ω : ℝ≥0∞)) ≤ ENNReal.ofReal budget) :
    P.toOuterMeasure {ω | ω ∉ bad ∧ θ ≤ peak ω} ≤ ENNReal.ofReal (1/16) := by
  have hs : 0 < 16 * budget := by positivity
  apply (ENNReal.mul_le_mul_iff_left (show ENNReal.ofReal (16*budget) ≠ 0 by positivity)
    ENNReal.ofReal_ne_top).mp
  refine (markov_ex _ _ _ _ ?_).trans (he.trans_eq ?_)
  · intro ω hω
    rw [ite_eq_right hω.1, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (ht.trans (by exact_mod_cast hω.2))
  · rw [← ENNReal.ofReal_mul (by norm_num), show (1:ℝ)/16*(16*budget) = budget by ring]

#print axioms stopped_loss_split
#print axioms overflow_of_expectation
end NFALM.Analysis
