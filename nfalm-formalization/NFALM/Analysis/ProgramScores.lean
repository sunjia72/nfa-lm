import NFALM.Analysis.Fallback
import NFALM.Analysis.ScoreLaw

/-! Joint score distribution for the adaptive decoder.
Call the program once per prefix, with a *single* shared precomputation.
Prove equality in distribution of the whole resulting array, so that
correlations between distinct candidates are also checked. -/
namespace NFALM.PaperAudit
open Analysis Program
open scoped Classical ENNReal
noncomputable section
/-- Indexing by parent and last symbol addresses every nonempty prefix
once, even if multiple accepting paths spell the same word. -/
theorem address_unique {Sym : Type} {n : ℕ} (w : List Sym)
    (hw : 0 < w.length) (hn : w.length ≤ n) :
    ∃! i : Address Sym n, asWord i = w := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton y a _ =>
    have hy : y.length < n := by simpa using hn
    refine ⟨⟨⟨y.length,hy⟩,y.get,a⟩, by simp [asWord], ?_⟩
    rintro ⟨k,x,b⟩ he
    change List.ofFn x ++ [b] = y ++ [a] at he
    have hk : k.val = y.length := by simpa using congrArg List.length he
    have hk' : k = ⟨y.length,hy⟩ := Fin.ext hk
    subst k
    obtain ⟨h1,h2⟩ := List.append_inj he (by simp)
    have hx : x = y.get := List.ofFn_injective (h1.trans (List.ofFn_get y).symm)
    have hb : b = a := by simpa using h2
    subst x b
    rfl

#print axioms address_unique
section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def allQueries (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (s : PreState Q ℝ Sym h) : PMF (Table Sym n) :=
  let e := Fintype.equivFin (Address Sym n)
  (ofFnM _ fun i => compute pmfRandom A M.toHMMParams n s (asWord (e.symm i))).map
    (fun t => t ∘ e)

def programScores (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  (precompute pmfRandom Real.log A M.toHMMParams n ε δ).bind (allQueries A M n)

def outputScores (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) {N : ℕ}
    (v : Fin N → Table Sym n) : Table Sym n :=
  fun i => computeOut A M.toHMMParams n (asWord i) (List.ofFn fun j => v j i)

/-- Fix even the individual precomputed repetitions. The two evaluation
orders give the same joint law, including all terminal and impossible words. -/
theorem conditional_joint (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (s : Fin par.nu → Rep Q ℝ Sym h) :
    allQueries A M n ⟨par,List.ofFn s⟩ =
      (ofFnM par.nu fun j => tableDraw A M n par (s j)).map (outputScores A M n) := by
  unfold allQueries tableDraw
  dsimp only
  simp only [compute_pmf_eq, mapM_ofFn_pmf, ofFnM_map, PMF.map_comp]
  rw [ofFnM_transpose]
  simp only [PMF.map_comp]
  unfold queryDraw
  congr 1
  funext v i
  simp only [Function.comp_apply,Equiv.symm_apply_apply,outputScores]

theorem programScores_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :
    programScores A M n ε δ =
      (ofFnM (thePar (h := h) A n ε δ).nu fun _ => core A M n ε δ).map
        (outputScores A M n) := by
  unfold programScores precompute core
  simp only [pmf_bind_eq,pmf_pure_eq,PMF.bind_bind,PMF.pure_bind]
  rw [mapM_const_pmf' _ _ _ (List.length_range)]
  simp only [map_eq_bind, PMF.bind_bind, PMF.pure_bind]
  simp only [← map_eq_bind]
  rw [← ofFnM_bind_iid _ (fun _ => repRun A M n ε δ)
    (fun _ => tableDraw A M n (thePar (h := h) A n ε δ)), PMF.map_bind]
  exact congrArg (PMF.bind _) (funext (conditional_joint A M n _))


def lookupScores {n : ℕ} (t : Table Sym n) : Ratios Sym :=
  fun k x a => if hk : k < n then t ⟨⟨k,hk⟩,x,a⟩ else 0

omit [DecidableEq Sym] in
theorem lookup_output (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) {N : ℕ}
    (v : Fin N → Table Sym n) :
    lookupScores (outputScores A M n v) = tableEstimate A M n v := by
  funext k x a
  by_cases hk : k < n <;> simp [lookupScores,outputScores,tableEstimate,asWord,hk]

/-- Every actual estimator output at a nonempty prefix is nonnegative,
and an impossible continuation is assigned zero even on a bad draw. -/
theorem supported_scores (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (t : Table Sym n) (ht : t ∈ (programScores A M n ε δ).support)
    (k : ℕ) (hk : k < n) (x : Fin k → Sym) (a : Sym) :
    0 ≤ lookupScores t k x a ∧
      (exactScore A M n k x a = 0 → lookupScores t k x a = 0) := by
  rw [programScores_eq,PMF.mem_support_map_iff] at ht
  obtain ⟨v,hv,rfl⟩ := ht
  rw [lookup_output]
  let N := (thePar (h := h) A n ε δ).nu
  have hN : 0 < N := Nat.ceil_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((one_lt_div hd.1).mpr hd.2)))
  obtain ⟨h1,h2⟩ := table_factor A M n ε δ hN v
    (fun j => marginal_support hv (fun v => v j)
      (ofFnM_marginal N (fun _ => core A M n ε δ) j)) k hk x a
  refine ⟨h1, fun hz => ?_⟩
  unfold exactScore at hz
  rw [h2,hz,zero_mul]

end
variable {Sym Q : Type} [LinearOrder Sym] [LinearOrder Q] [Fintype Sym] [Fintype Q] {h : ℕ}

/-- The paper's TV event for the joint program output and the fixed
completion rule. Acceptance holds for all supported tables. -/
theorem paper_distribution (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n) (hL : (A.lang n).Nonempty) (ε δ : ℝ)
    (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioo (0:ℝ) 1) (p : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n p).law k x →
      0 < normalizer p (exactScore A M n) k x) :
    (∀ t ∈ (programScores A M n ε δ).support, ∀ x,
        (weighted p (lookupScores t) (fixedFallback A n p)).law n x ≠ 0 →
        List.ofFn x ∈ A.lang n) ∧
    ENNReal.ofReal (1-δ) ≤ (programScores A M n ε δ).toOuterMeasure
      {t | tv ((weighted p (lookupScores t) (fixedFallback A n p)).law n)
        ((exactGenerator A M n p).law n) ≤ n*ε} := by
  rw [programScores_eq,PMF.toOuterMeasure_map_apply]
  constructor
  · intro t ht x
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨v,hv,rfl⟩ := ht
    rw [lookup_output]
    exact fixed_acceptance A M p n hL ε δ hd v hv x
  · simp only [Set.preimage_ofPred_eq, lookup_output]
    exact distribution_preservation A M n hn ε δ he hd p (fixedFallback A n p) hΓ

#print axioms programScores_eq
#print axioms supported_scores
#print axioms paper_distribution
end
end NFALM.PaperAudit
