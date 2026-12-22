import NFALM.Analysis.PaperEvents
import NFALM.Analysis.Generation

/-! The denominator condition and the literal prefix-sum form of Lemma 3
(sections/5_proof_sketch.tex, lines 35–64). -/
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

omit [DecidableEq Sym] in
theorem exact_alive (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n p).law k x →
      0 < normalizer p (exactScore A M n) k x)
    (k : ℕ) (hk : k ≤ n) (x : Fin k → Sym) (hx : 0 < (exactGenerator A M n p).law k x) :
    alive (normalizer p (exactScore A M n)) k x := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hp := (exactGenerator A M n p).law_nonneg k (Fin.init x)
    have hprev := lt_of_le_of_ne hp (Ne.symm (left_ne_zero_of_mul hx.ne'))
    exact ⟨ih (by omega) _ hprev, (hΓ k hk _ hprev).ne'⟩

omit [DecidableEq Sym] in
/-- The exact process can only reach a nonempty prefix with positive
HMM completion score. The terminal score is the acceptance indicator. -/
theorem exact_denominator_pos (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n p).law k x →
      0 < normalizer p (exactScore A M n) k x)
    (k : ℕ) (hk : k < n) (y : Fin (k+1) → Sym)
    (hy : 0 < (exactGenerator A M n p).law (k+1) y) :
    0 < completionProb A M n (List.ofFn y) := by
  let q := exactGenerator A M n p
  rw [Kernel.law] at hy
  have hprev := lt_of_le_of_ne (q.law_nonneg k (Fin.init y)) (Ne.symm (left_ne_zero_of_mul hy.ne'))
  have hp := lt_of_le_of_ne (q.nonneg k (Fin.init y) (y (Fin.last k)))
    (Ne.symm (right_ne_zero_of_mul hy.ne'))
  have hp' := mul_pos hp (hΓ k hk _ hprev)
  unfold q at hp'
  rw [exactGenerator,weighted_eq _ _ _ _ _ (exact_alive A M n p hΓ k hk.le _ hprev)
    (fun _ => completionProb_nonneg _ _ _ _)] at hp'
  rw [List.ofFn_succ',List.concat_eq_append]
  exact pos_of_mul_pos_right hp' (p.nonneg _ _ _)

/-- Sum the literal relative errors over positive exact prefix masses.
Each numerator is the guarded output of one repetition. -/
def exactLoss (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Kernel Sym)
    (t : Table Sym n) : ℝ :=
  let q := exactGenerator A M n p
  ∑ k ∈ Finset.range n,
    ∑ y ∈ Finset.univ.filter (fun y : Fin (k+1) → Sym => 0 < q.law (k+1) y),
      q.law (k+1) y *
        (tableEstimate A M n (fun _ : Fin 1 => t) k (Fin.init y) (y (Fin.last k)) /
          completionProb A M n (List.ofFn y) - 1)^2

omit [DecidableEq Sym] in
private theorem ratio_on_support (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (t : Table Sym n) (k : ℕ) (hk : k < n) (x : Fin k → Sym) (a : Sym)
    (hw : 0 < completionProb A M n (List.ofFn x ++ [a])) :
    tableEstimate A M n (fun _ : Fin 1 => t) k x a /
      completionProb A M n (List.ofFn x ++ [a]) = tableRatio A M n t k x a := by
  let y := List.ofFn x ++ [a]
  have hl : y.length = k+1 := by simp [y]
  simp only [tableEstimate,tableRatio,dite_eq_left hk]
  by_cases hn : k+1 = n
  · have ht : y.length = n := hl.trans hn
    have he (zs : List ℝ) : computeOut A M.toHMMParams n y zs = completionProb A M n y := by
      simp [computeOut,completionProb,ht,Set.indicator,Constraint.lang]
    rw [he,ite_eq_left hn,div_self hw.ne']
  · have ht : y.length ≠ n := hl ▸ hn
    have hz : M.prefixProb y ≠ 0 := by
      intro hz
      apply hw.ne'
      change completionProb A M n y = 0
      simp [completionProb,ht,hz]
    rw [computeOut,ite_eq_right ht,likelihood_eq_prefixProb,ite_eq_right hz,median_const (by decide),
      ite_eq_right hn,rel,ite_eq_right hw.ne']

omit [DecidableEq Sym] in
theorem exactLoss_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n p).law k x →
      0 < normalizer p (exactScore A M n) k x) (t : Table Sym n) :
    exactLoss A M n p t = integrated (exactGenerator A M n p) (tableRatio A M n t)
      (fun z => z^2) n := by
  unfold exactLoss integrated
  dsimp only
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_filter,sum_snoc]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let y : Fin (k+1) → Sym := Fin.snoc x a
  have hw : List.ofFn y = List.ofFn x ++ [a] := by
    rw [List.ofFn_succ',List.concat_eq_append]
    simp [y]
  split
  · rename_i hy
    have hp := exact_denominator_pos A M n p hΓ k (Finset.mem_range.mp hk) y hy
    rw [hw] at hp
    simp only [Kernel.law, Fin.init_snoc, Fin.snoc_last, show List.ofFn (Fin.snoc
      (α := fun _ => Sym) x a) = List.ofFn x ++ [a] from hw,
      ratio_on_support A M n t k (Finset.mem_range.mp hk) x a hp,mul_assoc]
  · rename_i hy
    have hz := le_antisymm (le_of_not_gt hy) ((exactGenerator A M n p).law_nonneg (k+1) y)
    simp only [Kernel.law,Fin.init_snoc,Fin.snoc_last] at hz
    rw [← mul_assoc,hz,zero_mul]

/-- Lemma 3 including the paper's event C, specialized to the exact
generator and the literal supported-prefix sum. -/
theorem paper_exact_loss [Fintype Q] (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (p : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n p).law k x →
      0 < normalizer p (exactScore A M n) k x) :
    (fullTable A M n ε δ).toOuterMeasure
      {v | ¬ paperGood A M n ε δ v.1 ∨
        2*n*(ε/(6+ε))^2 < exactLoss A M n p v.2}
      ≤ ENNReal.ofReal (3/16) := by
  simp only [exactLoss_eq A M n p hΓ]
  exact paper_integrated_one_core A M n hn ε δ he (exactGenerator A M n p)

#print axioms exact_denominator_pos
#print axioms paper_exact_loss
end
end NFALM.Analysis
