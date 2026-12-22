import NFALM.Model.Run

namespace NFALM.Analysis
open Program
section HMMFacts
variable {Sym : Type} {h : ℕ}

/-- INTERNAL: suffix weight `∑_y pathWeight b x y`. -/
noncomputable def tailW (M : HMMParams ℝ Sym h) (b : Option (Fin h)) (x : List Sym) : ℝ :=
  ∑ y : Fin x.length → Fin h, M.pathWeight b x (List.ofFn y)

/-- INTERNAL: the empty suffix has weight `1`. -/
theorem tailW_nil (M : HMMParams ℝ Sym h) (b : Option (Fin h)) : tailW M b [] = 1 := by
  simp [tailW, HMMParams.pathWeight]

/-- INTERNAL: one-step expansion of the suffix weight. -/
theorem tailW_cons (M : HMMParams ℝ Sym h) (b : Option (Fin h)) (a : Sym) (x : List Sym) :
    tailW M b (a :: x) = ∑ b' : Fin h, M.psi a b b' * tailW M (some b') x := by
  unfold tailW
  show ∑ y : Fin (x.length + 1) → Fin h, M.pathWeight b (a :: x) (List.ofFn y) = _
  rw [← (Fin.consEquiv (fun _ : Fin (x.length + 1) => Fin h)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ys _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ, HMMParams.pathWeight]

/-- INTERNAL: invariant of the forward recursion: total forward mass equals the start vector paired with suffix weights. -/
theorem foldl_forward_sum [Fintype Sym] (M : HMMParams ℝ Sym h)
    (step : (Option (Fin h) → ℝ) → Sym → Option (Fin h) → ℝ)
    (h0 : ∀ v a, step v a none = 0) (h1 : ∀ v a b', step v a (some b') = ∑ b, v b * M.psi a b b')
    (x : List Sym) (v : Option (Fin h) → ℝ) :
    ∑ b', (x.foldl step v) b' = ∑ b, v b * tailW M b x := by
  induction x generalizing v with
  | nil => simp [tailW_nil]
  | cons a x ih =>
    rw [List.foldl_cons, ih]
    simp only [tailW_cons, Fintype.sum_option, h0, h1, zero_mul, zero_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [add_mul, Finset.sum_mul]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

/-- INTERNAL: the forward algorithm computes `P_hmm(x)` (the paper's `P_hmm(x_{1:ℓ})`). TEXLINE: sections/4_method.tex:150 -/
theorem likelihood_eq_prefixProb [Fintype Sym] (M : HMMParams ℝ Sym h) (x : List Sym) :
    likelihood M x = M.prefixProb x := by
  unfold likelihood forward
  rw [foldl_forward_sum M _ (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp [tailW, HMMParams.prefixProb]

/-- INTERNAL: path weights are nonnegative. -/
theorem pathWeight_nonneg [Fintype Sym] (M : HMM Sym h) : ∀ (b : Option (Fin h)) (x : List Sym) (y : List (Fin h)),
    0 ≤ M.pathWeight b x y
  | _, [], [] => by simp [HMMParams.pathWeight]
  | b, a :: x, c :: y => by
    simp only [HMMParams.pathWeight]
    refine mul_nonneg ?_ (pathWeight_nonneg M _ x y)
    cases b with
    | none => exact mul_nonneg (M.init_nonneg c) (M.emit_nonneg c a)
    | some b => exact mul_nonneg (M.trans_nonneg b c) (M.emit_nonneg c a)
  | _, [], _ :: _ => by simp [HMMParams.pathWeight]
  | _, _ :: _, [] => by simp [HMMParams.pathWeight]

/-- INTERNAL: `P_hmm(x) ≥ 0`. -/
theorem prefixProb_nonneg [Fintype Sym] (M : HMM Sym h) (x : List Sym) : 0 ≤ M.prefixProb x :=
  Finset.sum_nonneg fun _ _ => pathWeight_nonneg M none x _

/-- INTERNAL: `P_hmm(α | x) ≥ 0` in every branch. -/
theorem completionProb_nonneg [Fintype Sym] {Q : Type} [DecidableEq Q] (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (x : List Sym) : 0 ≤ completionProb A M n x := by
  unfold completionProb
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun s _ => ?_) (prefixProb_nonneg M x)
    exact Set.indicator_nonneg (fun w _ => prefixProb_nonneg M w) _

end HMMFacts

variable {Sym Q : Type} [Fintype Sym] [LinearOrder Q] {h : ℕ}
/-- The total HMM weight of accepted suffixes from a set of states. Each
suffix word is counted once even when it admits several accepting runs. -/
noncomputable def suffixMass (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ)
    (R : Finset Q) (b : Option (Fin h)) : ℝ :=
  ∑ x : Fin k → Sym, if (A.evalFrom R (List.ofFn x) ∩ A.accept).Nonempty
    then tailW M.toHMMParams b (List.ofFn x) else 0

theorem forward_none (M : HMMParams ℝ Sym h) (w : List Sym) (hw : w ≠ []) :
    forward M w none = 0 := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a ih => simp [forward, List.foldl_append]

theorem prefixProb_append (M : HMMParams ℝ Sym h) (x y : List Sym) (hx : x ≠ []) :
    M.prefixProb (x ++ y) = ∑ b : Fin h, forward M x (some b) * tailW M (some b) y := by
  rw [← likelihood_eq_prefixProb]
  unfold likelihood forward
  rw [List.foldl_append, foldl_forward_sum M _ (fun _ _ => rfl) (fun _ _ _ => rfl)]
  change (∑ b, forward M x b * tailW M b y) = _
  rw [Fintype.sum_option, forward_none M x hx, zero_mul, zero_add]
  rfl

theorem forward_nonneg (M : HMM Sym h) (x : List Sym) (b : Option (Fin h)) :
    0 ≤ forward M.toHMMParams x b := by
  induction x using List.reverseRecOn generalizing b with
  | nil => simp [forward]; split <;> norm_num
  | append_singleton x a ih =>
    cases b with
    | none => rw [forward_none M.toHMMParams _ (by simp)]
    | some b =>
      unfold forward
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine Finset.sum_nonneg fun c _ => mul_nonneg (ih c) ?_
      cases c with
      | none => exact mul_nonneg (M.init_nonneg b) (M.emit_nonneg b a)
      | some c => exact mul_nonneg (M.trans_nonneg c b) (M.emit_nonneg b a)

theorem posterior_nonneg (M : HMM Sym h) (x : List Sym) (b : Fin h) :
    0 ≤ posterior M.toHMMParams x b := by
  unfold posterior
  rw [likelihood_eq_prefixProb]
  exact div_nonneg (forward_nonneg M x _) (prefixProb_nonneg M x)

/-- Posterior decomposition of the completion score, including zero-likelihood
prefixes by the convention that a real quotient with denominator zero is zero. -/
theorem completion_posterior (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (x : List Sym) (hx : x ≠ []) (hl : x.length < n) :
    completionProb A M n x = ∑ b : Fin h, posterior M.toHMMParams x b *
      suffixMass A M (n-x.length) (A.evalFrom {A.start} x) (some b) := by
  unfold completionProb posterior
  simp only [ite_eq_right hl.ne, likelihood_eq_prefixProb]
  by_cases hz : M.prefixProb x = 0
  · simp [hz]
  rw [ite_eq_right hz]
  unfold suffixMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  let w := List.ofFn y
  have he : x ++ w ∈ A.lang n ↔ (A.evalFrom (A.evalFrom {A.start} x) w ∩ A.accept).Nonempty := by
    have hlen : (x ++ w).length = n := by simp [w]; omega
    simp [Constraint.lang, hlen, Constraint.evalFrom, List.foldl_append]
  by_cases ha : x ++ w ∈ A.lang n
  · rw [Set.indicator_of_mem ha, prefixProb_append _ _ _ hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ite_eq_left (he.mp ha)]
    ring
  · rw [Set.indicator_of_notMem ha, zero_mul]
    exact (Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (mt he.mpr ha), mul_zero]).symm

#print axioms completion_posterior
end NFALM.Analysis
