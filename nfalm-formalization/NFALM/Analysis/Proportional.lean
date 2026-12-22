import NFALM.Analysis.Reveal
import NFALM.Analysis.Trajectory
import Mathlib.Data.List.OfFn

/-! Instantiate the generation loop with proportional token sampling.
For each supported table its conditional word law agrees with the
weighted kernel in the distribution theorem, including early fallback. -/
namespace NFALM.PaperAudit
open Analysis Program
open scoped Classical ENNReal
noncomputable section
variable {Sym : Type} [Fintype Sym]

def lmOf (p : Kernel Sym) (x : List Sym) (a : Sym) : ℝ := p.prob x.length x.get a

/-- The default is used only to totalize the sampler. The loop never
calls it with invalid weights on a supported table. -/
def proportional (p : Kernel Sym) (w : Sym → ℝ) : PMF Sym :=
  if h : (∀ a, 0 ≤ w a) ∧ 0 < ∑ a, w a then
    PMF.ofFintype (fun a => ENNReal.ofReal (w a / ∑ b, w b)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (h.1 a) h.2.le)]
      rw [← Finset.sum_div,div_self h.2.ne', ENNReal.ofReal_one])
  else tokenLaw p []

theorem proportional_apply (p : Kernel Sym) (w : Sym → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ht : 0 < ∑ a, w a) (a : Sym) :
    proportional p w a = ENNReal.ofReal (w a / ∑ b, w b) := by
  rw [proportional, dite_eq_left ⟨hw,ht⟩]
  rfl

omit [Fintype Sym] in
theorem alive_append (Z : (k : ℕ) → (Fin k → Sym) → ℝ) (x : List Sym) (a : Sym) :
    alive Z (x ++ [a]).length (x ++ [a]).get ↔ alive Z x.length x.get ∧ Z x.length x.get ≠ 0 := by
  let y : Fin (x.length+1) → Sym := Fin.snoc x.get a
  have h : List.equivSigmaTuple (x ++ [a]) = ⟨x.length+1,y⟩ := by
    apply List.equivSigmaTuple.symm.injective
    rw [Equiv.symm_apply_apply]
    change x ++ [a] = List.ofFn y
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [y]
  have he := congrArg (fun v : Σ k, Fin k → Sym => alive Z v.1 v.2) h
  change alive Z (x ++ [a]).length (x ++ [a]).get = alive Z (x.length+1) y at he
  rw [he,alive]
  simp [y]

theorem bind_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  apply PMF.ext
  intro b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  rw [h a ((PMF.mem_support_iff p a).mpr ha)]

variable {Q : Type} [LinearOrder Sym] [LinearOrder Q] [Fintype Q] {h : ℕ}

/-- The fixed fallback as a sequence of deterministic next-token
decisions gives exactly the whole completion returned by the program. -/
theorem trajectory_stopped (A : Constraint Sym Q) (n : ℕ) (p : Kernel Sym)
    (s : Ratios Sym) (k : ℕ) (x : List Sym) (hx : x.length + k = n)
    (hv : viable A (A.evalFrom {A.start} x) k)
    (hs : ¬ alive (normalizer p s) x.length x.get ∨ normalizer p s x.length x.get = 0) :
    trajectory (weighted p s (fixedFallback A n p)) k x =
      PMF.pure (x ++ completion A k (A.evalFrom {A.start} x)) := by
  induction k generalizing x with
  | zero => simp [trajectory,completion]
  | succ k ih =>
    obtain ⟨a,ha,hv⟩ := completion_step A _ _ hv
    have he : ¬ (alive (normalizer p s) x.length x.get ∧
        0 < normalizer p s x.length x.get ∧ ∀ a, 0 ≤ s x.length x.get a) := by
      intro hn
      exact hs.elim (fun h => h hn.1) (fun h => hn.2.1.ne' h)
    have hstep : tokenLaw (weighted p s (fixedFallback A n p)) x = PMF.pure a := by
      apply PMF.ext
      intro b
      rw [tokenLaw_apply,PMF.pure_apply]
      have hlen : n - x.length = k+1 := by omega
      simp only [weighted,ite_eq_right he,fixedFallback,List.ofFn_get,hlen,ha]
      by_cases hb : b = a <;> simp [hb]
    rw [trajectory,hstep,PMF.pure_bind,ha]
    have hs' : ¬ alive (normalizer p s) (x ++ [a]).length (x ++ [a]).get := by
      rw [alive_append]
      exact fun hh => hs.elim (fun h => h hh.1) (fun h => hh.2 h)
    rw [ih (x ++ [a]) (by simp; omega) (by
      simpa only [Constraint.evalFrom,List.foldl_append] using hv) (Or.inl hs')]
    simp [Constraint.evalFrom]

theorem frozenLoop_trajectory (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (p : Kernel Sym) (t : Table Sym n)
    (ht : t ∈ (programScores A M n ε δ).support)
    (k : ℕ) (x : List Sym) (hx : x.length + k = n)
    (hv : viable A (A.evalFrom {A.start} x) k)
    (ha : alive (normalizer p (lookupScores t)) x.length x.get) :
    frozenLoop A n t (proportional p) (lmOf p) k x =
      trajectory (weighted p (lookupScores t) (fixedFallback A n p)) k x := by
  induction k generalizing x with
  | zero => simp [frozenLoop,trajectory]
  | succ k ih =>
    let w := fun a => lmOf p x a * lookupScores t x.length x.get a
    have hs := supported_scores A M n ε δ hd t ht x.length (by omega) x.get
    have hw (a : Sym) : 0 ≤ w a := mul_nonneg (p.nonneg _ _ _) (hs a).1
    rw [frozenLoop]
    dsimp only
    split
    · rename_i hz
      rw [trajectory_stopped A n p _ _ x hx hv (Or.inr hz)]
      rw [show n-x.length = k+1 by omega]
    · rename_i hz
      have hp : 0 < ∑ a, w a :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun a _ => hw a)) (Ne.symm hz)
      have hstep : tokenLaw (weighted p (lookupScores t) (fixedFallback A n p)) x =
          proportional p w := by
        apply PMF.ext
        intro a
        rw [tokenLaw_apply,proportional_apply p w hw hp]
        unfold weighted
        dsimp only
        rw [ite_eq_left ⟨ha,hp,fun b => (hs b).1⟩]
        rfl
      rw [trajectory,hstep]
      apply bind_on_support
      intro a hmem
      have hne : w a ≠ 0 := by
        intro hz
        have hne := (PMF.mem_support_iff _ _).mp hmem
        exact hne (by rw [proportional_apply p w hw hp,hz,zero_div,ENNReal.ofReal_zero])
      have hs' : exactScore A M n x.length x.get a ≠ 0 := by
        intro hz
        exact hne (by unfold w; rw [(hs a).2 hz,mul_zero])
      have hc : completionProb A M n (x ++ [a]) ≠ 0 := by
        simpa only [exactScore,List.ofFn_get] using hs'
      have hv' := viable_of_completion A M n _ hc
      rw [show n - (x ++ [a]).length = k by simp; omega] at hv'
      exact ih _ (by simp; omega) hv' ((alive_append _ x a).mpr ⟨ha,hz⟩)

/-- The law compared in the paper is exactly the decoder's output law
conditional on the table of preprocessing and estimation coins. -/
theorem frozenLoop_apply (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hL : (A.lang n).Nonempty) (ε δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (p : Kernel Sym) (t : Table Sym n) (ht : t ∈ (programScores A M n ε δ).support)
    (x : Fin n → Sym) :
    frozenLoop A n t (proportional p) (lmOf p) n [] (List.ofFn x) =
      ENNReal.ofReal ((weighted p (lookupScores t) (fixedFallback A n p)).law n x) := by
  obtain ⟨y,hy⟩ := hL
  have hv := viable_word A {A.start} y hy.2
  rw [hy.1] at hv
  rw [frozenLoop_trajectory A M n ε δ hd p t ht n [] (by simp) hv trivial,trajectory_apply]

/-- Running the proportional decoder on demand averages the conditional
trajectories in the TV theorem over exactly the program's table law. -/
theorem generate_trajectory (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hL : (A.lang n).Nonempty) (ε δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (p : Kernel Sym) :
    generate pmfRandom (proportional p) Real.log A M.toHMMParams n ε δ (lmOf p) =
      (programScores A M n ε δ).bind (fun t =>
        trajectory (weighted p (lookupScores t) (fixedFallback A n p)) n []) := by
  rw [← programScores_generate A M n ε δ (proportional p) (lmOf p)]
  apply bind_on_support
  intro t ht
  obtain ⟨y,hy⟩ := hL
  have hv := viable_word A {A.start} y hy.2
  rw [hy.1] at hv
  exact frozenLoop_trajectory A M n ε δ hd p t ht n [] (by simp) hv trivial

/-- Theorem 2 with the conditional decoder PMF on words. Averaging the
same frozen loop gives Program.generate by programScores_generate. -/
theorem generate_distribution (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (hL : (A.lang n).Nonempty) (ε δ : ℝ)
    (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioo (0:ℝ) 1) (p : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n p).law k x →
      0 < normalizer p (exactScore A M n) k x) :
    ENNReal.ofReal (1-δ) ≤ (programScores A M n ε δ).toOuterMeasure
      {t | tv (fun x : Fin n → Sym =>
          (frozenLoop A n t (proportional p) (lmOf p) n [] (List.ofFn x)).toReal)
        ((exactGenerator A M n p).law n) ≤ n*ε} := by
  refine le_trans (paper_distribution A M n hn hL ε δ he hd p hΓ).2 (pmf_mono_support _ ?_)
  intro t ht htv
  have heq (x : Fin n → Sym) :
      (frozenLoop A n t (proportional p) (lmOf p) n [] (List.ofFn x)).toReal =
        (weighted p (lookupScores t) (fixedFallback A n p)).law n x := by
    rw [frozenLoop_apply A M n hL ε δ hd p t ht x, ENNReal.toReal_ofReal (Kernel.law_nonneg _ _ _)]
  simp only [Set.mem_ofPred_eq,heq]
  exact htv

#print axioms frozenLoop_apply
#print axioms generate_trajectory
#print axioms generate_distribution
end
end NFALM.PaperAudit
