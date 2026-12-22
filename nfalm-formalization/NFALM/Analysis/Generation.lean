import NFALM.Analysis.Scores
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym : Type} [Fintype Sym]

def normalizer (p : Kernel Sym) (s : Ratios Sym) (k : ℕ) (x : Fin k → Sym) :=
  ∑ a, p.prob k x a * s k x a

/-- A zero normalizer switches the remaining draws to the fallback
kernel. Its values after the first such prefix do not enter the bound. -/
def weighted (p : Kernel Sym) (s : Ratios Sym) (fallback : Kernel Sym) : Kernel Sym where
  prob k x a :=
    if alive (normalizer p s) k x ∧ 0 < normalizer p s k x ∧ ∀ a, 0 ≤ s k x a then
      p.prob k x a * s k x a / normalizer p s k x else fallback.prob k x a
  nonneg k x a := by
    split
    · rename_i h
      exact div_nonneg (mul_nonneg (p.nonneg _ _ _) (h.2.2 _)) h.2.1.le
    · exact fallback.nonneg _ _ _
  total k x := by
    split
    · rename_i h
      rw [← Finset.sum_div]
      exact div_self h.2.1.ne'
    · exact fallback.total _ _

theorem weighted_eq (p : Kernel Sym) (s : Ratios Sym) (fallback : Kernel Sym)
    (k : ℕ) (x : Fin k → Sym) (h : alive (normalizer p s) k x)
    (hn : ∀ a, 0 ≤ s k x a) (a : Sym) :
    (weighted p s fallback).prob k x a * normalizer p s k x = p.prob k x a * s k x a := by
  unfold weighted
  dsimp only
  by_cases hp : 0 < normalizer p s k x
  · rw [ite_eq_left ⟨h,hp,hn⟩,div_mul_cancel₀ _ hp.ne']
  · have h0 (a) := mul_nonneg (p.nonneg k x a) (hn a)
    have hz := le_antisymm (le_of_not_gt hp) (Finset.sum_nonneg (fun a _ => h0 a))
    rw [hz,mul_zero]
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ => h0 a)).mp hz a (Finset.mem_univ _)).symm

theorem alive_of_ratio (Z W : (k : ℕ) → (Fin k → Sym) → ℝ) (k : ℕ) (x : Fin k → Sym)
    (h : alive (fun k x => Z k x / W k x) k x) : alive Z k x ∧ alive W k x := by
  induction k with
  | zero => exact ⟨trivial,trivial⟩
  | succ k ih =>
    obtain ⟨hz,hw⟩ := ih _ h.1
    exact ⟨⟨hz,fun he => h.2 (by simp [he])⟩,⟨hw,fun he => h.2 (by simp [he])⟩⟩

variable {Q : Type} [LinearOrder Q] [DecidableEq Sym] {h : ℕ}

def exactScore (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) : Ratios Sym :=
  fun _ x a => completionProb A M n (List.ofFn x ++ [a])

def exactGenerator (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Kernel Sym) :=
  weighted p (exactScore A M n) p

def approxGenerator (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p fallback : Kernel Sym) {N : ℕ} (v : Fin N → Table Sym n) :=
  weighted p (tableEstimate A M n v) fallback

theorem score_identity (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p fallback : Kernel Sym)
    (ε δ : ℝ) {N : ℕ} (hn : 0 < N) (v : Fin N → Table Sym n)
    (hv : ∀ j, v j ∈ (core A M n ε δ).support)
    (k : ℕ) (hk : k < n) (x : Fin k → Sym)
    (ha : alive (fun k x => normalizer p (tableEstimate A M n v) k x /
      normalizer p (exactScore A M n) k x) k x)
    (hz : 0 < normalizer p (exactScore A M n) k x) (a : Sym) :
    (approxGenerator A M n p fallback v).prob k x a *
      (normalizer p (tableEstimate A M n v) k x / normalizer p (exactScore A M n) k x) =
      (exactGenerator A M n p).prob k x a * ratioMedian (tableRatio A M n ∘ v) k x a := by
  obtain ⟨h1,h2⟩ := alive_of_ratio _ _ k x ha
  have he := table_factor A M n ε δ hn v hv k hk x
  have hm := weighted_eq p (exactScore A M n) p k x h2 (fun _ => completionProb_nonneg _ _ _ _) a
  unfold approxGenerator exactGenerator
  rw [← mul_div_assoc, weighted_eq p _ _ _ _ h1 (fun a => (he a).1),
    (he a).2,div_eq_iff hz.ne']
  change _ * (exactScore A M n k x a * _) = _
  rw [← mul_assoc, ← hm]
  ring

#print axioms score_identity
end
end NFALM.Analysis
