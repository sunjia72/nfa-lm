import NFALM.Model.Run

/-! Finite total variation for next-token laws and autoregressive sequences. -/
namespace NFALM.Analysis
noncomputable section
variable {α : Type} [Fintype α]

def tv (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

/-- Lemma 5. The cross-multiplied reweighting identity remains valid with an
arbitrary fallback distribution q when the approximate normalizer is zero. -/
theorem normalized_reweighting (p q r : α → ℝ) (Z : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (sp : ∑ a, p a = 1) (sq : ∑ a, q a = 1)
    (hr : ∀ a, q a * Z = p a * r a) :
    tv q p ≤ ∑ a, p a * |r a - 1| := by
  have he (a : α) : |p a * r a - p a| = p a * |r a - 1| := by
    rw [show p a * r a - p a = p a * (r a - 1) by ring, abs_mul, abs_of_nonneg (hp a)]
  have hz : |Z - 1| ≤ ∑ a, p a * |r a - 1| := by
    have h := Finset.abs_sum_le_sum_abs (fun a => p a * r a - p a) Finset.univ
    simp_rw [he] at h
    rw [Finset.sum_sub_distrib, sp] at h
    simp_rw [← hr] at h
    rwa [← Finset.sum_mul, sq, one_mul] at h
  have ht (a : α) : |q a - p a| ≤ q a * |Z - 1| + p a * |r a - 1| := by
    have h := abs_sub_le (q a) (q a * Z) (p a)
    have hq' : |q a - q a * Z| = q a * |Z - 1| := by
      rw [abs_sub_comm, show q a * Z - q a = q a * (Z - 1) by ring, abs_mul, abs_of_nonneg (hq a)]
    rwa [hq', hr, he] at h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ht a)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq, one_mul] at hsum
  unfold tv
  linarith

/-- A next-token distribution for every possible prefix. -/
structure Kernel (α : Type) [Fintype α] where
  prob : (k : ℕ) → (Fin k → α) → α → ℝ
  nonneg : ∀ k x a, 0 ≤ prob k x a
  total : ∀ k x, ∑ a, prob k x a = 1

def Kernel.law (p : Kernel α) : (k : ℕ) → (Fin k → α) → ℝ
  | 0, _ => 1
  | k+1, x => p.law k (Fin.init x) * p.prob k (Fin.init x) (x (Fin.last k))

theorem Kernel.law_nonneg (p : Kernel α) (n : ℕ) (x : Fin n → α) : 0 ≤ p.law n x := by
  induction n with
  | zero => simp [law]
  | succ k ih => exact mul_nonneg (ih _) (p.nonneg _ _ _)

theorem sum_snoc (k : ℕ) (f : (Fin (k+1) → α) → ℝ) :
    ∑ x, f x = ∑ x : Fin k → α, ∑ a : α, f (Fin.snoc (α := fun _ => α) x a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (n := k) (fun _ => α)) f, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem Kernel.law_total (p : Kernel α) (n : ℕ) : ∑ x, p.law n x = 1 := by
  induction n with
  | zero => simp [law]
  | succ k ih =>
    rw [sum_snoc]
    simp only [law, Fin.init_snoc, Fin.snoc_last, ← Finset.mul_sum, p.total, mul_one]
    exact ih

/-- Lemma 6. Grow the word by one token, charging the discrepancy of the two
conditional laws against the exact prefix probability. -/
theorem sequential_tv (p q : Kernel α) (n : ℕ) :
    tv (q.law n) (p.law n) ≤ ∑ k ∈ Finset.range n,
      ∑ x, p.law k x * tv (q.prob k x) (p.prob k x) := by
  induction n with
  | zero => simp [tv, Kernel.law]
  | succ k ih =>
    have hstep (x : Fin k → α) :
        ∑ a, |q.law k x * q.prob k x a - p.law k x * p.prob k x a| ≤
        |q.law k x - p.law k x| + 2 * (p.law k x * tv (q.prob k x) (p.prob k x)) := by
      have ht (a : α) := abs_sub_le (q.law k x * q.prob k x a)
        (p.law k x * q.prob k x a) (p.law k x * p.prob k x a)
      refine (Finset.sum_le_sum (fun a _ => ht a)).trans_eq ?_
      rw [Finset.sum_add_distrib]
      simp_rw [← sub_mul, ← mul_sub, abs_mul, abs_of_nonneg (p.law_nonneg k x),
        abs_of_nonneg (q.nonneg k x _)]
      rw [← Finset.mul_sum, q.total, mul_one, ← Finset.mul_sum]
      unfold tv
      ring
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hstep x)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [Finset.sum_range_succ, tv, sum_snoc]
    simp only [Kernel.law, Fin.init_snoc, Fin.snoc_last]
    rw [tv] at ih
    linarith

#print axioms normalized_reweighting
#print axioms sequential_tv
end
end NFALM.Analysis
