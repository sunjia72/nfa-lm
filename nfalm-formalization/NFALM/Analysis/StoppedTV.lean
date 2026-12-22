import NFALM.Analysis.TotalVariation

/-! First-fallback comparison for constrained generation. After a fallback,
charge both prefix masses in full. Their sum is conserved under every further
transition, so the proof requires no agreement with the sampler after stopping. -/
namespace NFALM.Analysis
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α]

def alive (Z : (k : ℕ) → (Fin k → α) → ℝ) : (k : ℕ) → (Fin k → α) → Prop
  | 0, _ => True
  | k+1, x => alive Z k (Fin.init x) ∧ Z k (Fin.init x) ≠ 0

def charge (live : Prop) (u v : ℝ) : ℝ := if live then |v-u| else v+u

theorem charge_step (p q r : α → ℝ) (Z u v : ℝ) (live : Prop)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hu : 0 ≤ u)
    (sp : ∑ a, p a = 1) (sq : ∑ a, q a = 1)
    (hr : live → 0 < u → ∀ a, q a * Z = p a * r a) :
    ∑ a, charge (live ∧ Z ≠ 0) (u*p a) (v*q a) ≤
      charge live u v + 2*u*(∑ a, p a * |r a - 1|) := by
  have hnon : 0 ≤ ∑ a, p a * |r a - 1| :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (abs_nonneg _)
  by_cases hl : live
  · by_cases hz : Z = 0
    · simp only [charge, hl, hz, ne_eq, not_true_eq_false, and_false, ite_false, ite_true,
        Finset.sum_add_distrib, ← Finset.mul_sum, sp, sq, mul_one]
      rcases hu.eq_or_lt with he | hu'
      · subst u; simpa using le_abs_self v
      have hone : ∑ a, p a * |r a - 1| = 1 := by
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) sp
        have he := hr hl hu' a
        rw [hz, mul_zero, eq_comm, mul_eq_zero] at he
        rcases he with h | h <;> simp [h]
      rw [hone]; linarith [le_abs_self (v-u)]
    · simp only [charge, hl, true_and, ite_eq_left hz, ite_true]
      have ht (a : α) := abs_sub_le (v*q a) (u*q a) (u*p a)
      refine (Finset.sum_le_sum (fun a _ => ht a)).trans ?_
      rw [Finset.sum_add_distrib]
      simp_rw [← sub_mul, ← mul_sub, abs_mul, abs_of_nonneg hu, abs_of_nonneg (hq _)]
      rw [← Finset.mul_sum, sq, mul_one, ← Finset.mul_sum]
      rcases hu.eq_or_lt with he | hu'
      · simp [← he]
      have h := normalized_reweighting p q r Z hp hq sp sq (hr hl hu')
      unfold tv at h
      linarith [mul_le_mul_of_nonneg_left h hu]
  · simp only [charge, hl, false_and, ite_false, Finset.sum_add_distrib, ← Finset.mul_sum,
      sp, sq, mul_one]
    exact le_add_of_nonneg_right (by positivity)

variable (p q : Kernel α) (Z : (k : ℕ) → (Fin k → α) → ℝ)
    (r : (k : ℕ) → (Fin k → α) → α → ℝ)

def integrated (p : Kernel α) (r : (k : ℕ) → (Fin k → α) → α → ℝ)
    (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ x, p.law k x * ∑ a, p.prob k x a * f (r k x a - 1)

theorem stopped_tv (n : ℕ)
    (hr : ∀ k < n, ∀ x, alive Z k x → 0 < p.law k x →
      ∀ a, q.prob k x a * Z k x = p.prob k x a * r k x a) :
    tv (q.law n) (p.law n) ≤ integrated p r abs n := by
  have bound (m : ℕ) (hm : m ≤ n) :
      ∑ x, charge (alive Z m x) (p.law m x) (q.law m x) ≤ 2 * integrated p r abs m := by
    induction m with
    | zero => simp [charge, alive, Kernel.law, integrated]
    | succ k ih =>
      rw [sum_snoc]
      simp only [Kernel.law, alive, Fin.init_snoc, Fin.snoc_last]
      refine (Finset.sum_le_sum (fun x _ => charge_step _ _ _ _ _ _ _
        (p.nonneg k x) (q.nonneg k x) (p.law_nonneg k x) (p.total k x) (q.total k x)
        (hr k hm x))).trans ?_
      rw [Finset.sum_add_distrib]
      simp_rw [mul_assoc (2 : ℝ)]
      rw [← Finset.mul_sum]
      have hi := ih (by omega)
      unfold integrated at *
      rw [Finset.sum_range_succ, mul_add]
      exact add_le_add_left hi _
  have hpoint (x : Fin n → α) :
      |q.law n x - p.law n x| ≤ charge (alive Z n x) (p.law n x) (q.law n x) := by
    unfold charge
    split
    · exact le_rfl
    · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (q.law_nonneg _ _),
        abs_of_nonneg (p.law_nonneg _ _)])
  unfold tv
  linarith [(Finset.sum_le_sum (fun x _ => hpoint x)).trans (bound n le_rfl)]

/-- Pointwise Young inequality summed under the exact marginals. -/
theorem integrated_abs_le (n : ℕ) (ε : ℝ) :
    2 * ε * integrated p r abs n ≤ integrated p r (fun t => t^2) n + n * ε^2 := by
  have h (k : ℕ) (x : Fin k → α) :
      2 * ε * (∑ a, p.prob k x a * |r k x a - 1|) ≤
      (∑ a, p.prob k x a * (r k x a - 1)^2) + ε^2 := by
    have hpt (a : α) := mul_le_mul_of_nonneg_left
      (show 2*ε*|r k x a - 1| ≤ (r k x a - 1)^2 + ε^2 by
        nlinarith [sq_nonneg (|r k x a - 1| - ε), sq_abs (r k x a - 1)]) (p.nonneg k x a)
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpt a)
    simp_rw [mul_add, mul_left_comm (p.prob k x _) (2 * ε)] at hb
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, p.total, one_mul] at hb
  have hk (k : ℕ) :
      2 * ε * (∑ x, p.law k x * ∑ a, p.prob k x a * |r k x a - 1|) ≤
      (∑ x, p.law k x * ∑ a, p.prob k x a * (r k x a - 1)^2) + ε^2 := by
    have hb := Finset.sum_le_sum (s := Finset.univ)
      (fun x _ => mul_le_mul_of_nonneg_left (h k x) (p.law_nonneg k x))
    simp_rw [mul_add, mul_left_comm (p.law k _) (2 * ε)] at hb
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, p.law_total, one_mul] at hb
  have ht := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hk k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  exact ht

/-- Deterministic part of Theorem 2 after amplification of integrated error. -/
theorem tv_of_integrated (n : ℕ) {ε : ℝ} (he : 0 < ε)
    (hr : ∀ k < n, ∀ x, alive Z k x → 0 < p.law k x →
      ∀ a, q.prob k x a * Z k x = p.prob k x a * r k x a)
    (hΔ : integrated p r (fun t => t^2) n ≤ 32*n*(ε/(6+ε))^2) :
    tv (q.law n) (p.law n) ≤ n * ε := by
  have hk : ε/(6+ε) ≤ ε/6 := div_le_div_of_nonneg_left he.le (by norm_num) (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity) hk 2
  have hd : integrated p r (fun t => t^2) n ≤ n * ε^2 := by
    refine hΔ.trans ?_
    have hi : 32 * (ε/(6+ε))^2 ≤ ε^2 := by nlinarith [sq_nonneg ε]
    nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) n)]
  refine (stopped_tv p q Z r n hr).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  nlinarith [integrated_abs_le p r n ε]

#print axioms tv_of_integrated
end
end NFALM.Analysis
