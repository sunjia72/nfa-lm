import NFALM.Model.Run
import NFALM.Model.Prior
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Finite PMF identities and amplification for the NFA-LM estimator. -/
set_option autoImplicit false

open scoped ENNReal

namespace NFALM.Analysis
open NFALM.Program

/-- INTERNAL: monadic bind in `PMF` is `PMF.bind`. -/
theorem pmf_bind_eq {α β : Type} (p : PMF α) (f : α → PMF β) : (p >>= f) = p.bind f := rfl
/-- INTERNAL: monadic `pure` in `PMF` is `PMF.pure`. -/
theorem pmf_pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl

/-- INTERNAL: `PMF` is a lawful monad (needed for `List.mapM_cons`). -/
instance instLawfulMonadPMF : LawfulMonad PMF :=
  LawfulMonad.mk' PMF (fun x => PMF.map_id x) (fun x f => PMF.pure_bind x f)
    (fun x f g => PMF.bind_bind x f g)

/-- INTERNAL: unfolding `ofFnM` at `k + 1` in `PMF`. -/
theorem ofFnM_succ_pmf {α : Type} (k : ℕ) (f : Fin (k+1) → PMF α) :
    ofFnM (k+1) f = (f 0).bind fun a => PMF.map (Fin.cons a) (ofFnM k fun i => f i.succ) := rfl

/-- INTERNAL: unfolding `ofFnM` at `0` in `PMF`. -/
theorem ofFnM_zero_pmf {α : Type} (f : Fin 0 → PMF α) : ofFnM 0 f = PMF.pure Fin.elim0 := rfl

/-- INTERNAL: coordinatewise pushforward commutes with `ofFnM`. -/
theorem ofFnM_map {α β : Type} (k : ℕ) (f : Fin k → PMF α) (φ : Fin k → α → β) :
    ofFnM k (fun l => PMF.map (φ l) (f l)) = PMF.map (fun v l => φ l (v l)) (ofFnM k f) := by
  induction k with
  | zero =>
    rw [ofFnM_zero_pmf, ofFnM_zero_pmf, PMF.pure_map]; congr 1; funext l; exact l.elim0
  | succ k ih =>
    rw [ofFnM_succ_pmf, ofFnM_succ_pmf, PMF.map_bind, PMF.bind_map]
    rw [ih (fun i => f i.succ) (fun i => φ i.succ)]
    congr 1; funext a
    simp only [Function.comp, PMF.map_comp]
    congr 1; funext v; funext l
    refine Fin.cases ?_ ?_ l <;> simp


/-- INTERNAL: `PMF.map` as a bind. -/
theorem map_eq_bind {α β : Type} (f : α → β) (p : PMF α) : PMF.map f p = p.bind (fun a => PMF.pure (f a)) := rfl

/-- INTERNAL: `ofFnM` of coordinatewise independent pairs is the product of the two `ofFnM`s. -/
theorem ofFnM_zip {α β γ : Type} (k : ℕ) (f : Fin k → PMF α) (g : Fin k → PMF β)
    (c : Fin k → α → β → γ) :
    ofFnM k (fun l => (f l).bind (fun a => PMF.map (c l a) (g l))) =
      (ofFnM k f).bind (fun v => PMF.map (fun w l => c l (v l) (w l)) (ofFnM k g)) := by
  induction k with
  | zero =>
    simp only [ofFnM_zero_pmf, PMF.pure_bind, PMF.pure_map]; congr 1; funext l; exact l.elim0
  | succ k ih =>
    rw [ofFnM_succ_pmf, ofFnM_succ_pmf, ofFnM_succ_pmf]
    rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => c i.succ)]
    simp only [map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext a
    rw [PMF.bind_comm]
    congr 1; funext b; congr 1; funext v; congr 1; funext w
    congr 1; funext l
    refine Fin.cases ?_ ?_ l <;> simp

/-- INTERNAL: `ofFnM` of point masses is a point mass. -/
theorem ofFnM_pure {α : Type} (k : ℕ) (a : Fin k → α) :
    ofFnM k (fun l => PMF.pure (a l)) = PMF.pure a := by
  induction k with
  | zero => rw [ofFnM_zero_pmf]; congr 1; funext l; exact l.elim0
  | succ k ih =>
    rw [ofFnM_succ_pmf, PMF.pure_bind, ih (fun i => a i.succ), PMF.pure_map]
    congr 1; funext l; refine Fin.cases ?_ ?_ l <;> simp

/-- INTERNAL: prefix-major and repetition-major sampling orders give the same law (transpose). TEXLINE: sections/99_appendix.tex:415-425 -/
theorem ofFnM_transpose {α : Type} (n k : ℕ) (F : Fin n → Fin k → PMF α) :
    ofFnM n (fun l => ofFnM k (F l)) =
      PMF.map (fun E l j => E j l) (ofFnM k (fun j => ofFnM n (fun l => F l j))) := by
  induction k with
  | zero =>
    simp only [ofFnM_zero_pmf, PMF.pure_map]
    rw [ofFnM_pure n (fun _ => Fin.elim0)]
    congr 1; funext l j; exact j.elim0
  | succ k ih =>
    simp only [ofFnM_succ_pmf]
    refine (ofFnM_zip n (fun l => F l 0) (fun l => ofFnM k fun i => F l i.succ)
      (fun _ a v => (Fin.cons a v : Fin (k+1) → α))).trans ?_
    rw [ih (fun l i => F l i.succ)]
    simp only [map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext a; congr 1; funext E; congr 1; funext l; funext j
    refine Fin.cases ?_ ?_ j <;> simp

/-- INTERNAL: sampling all repetitions, then each repetition's query coins, equals sampling each repetition with its coins independently. -/
theorem ofFnM_bind_iid {α β : Type} (k : ℕ) (f : Fin k → PMF α) (G : Fin k → α → PMF β) :
    (ofFnM k f).bind (fun R => ofFnM k (fun j => G j (R j))) = ofFnM k (fun j => (f j).bind (G j)) := by
  induction k with
  | zero => simp only [ofFnM_zero_pmf, PMF.pure_bind]
  | succ k ih =>
    simp only [ofFnM_succ_pmf, map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    rw [← ih (fun i => f i.succ) (fun i => G i.succ)]
    simp only [PMF.bind_bind, Fin.cons_zero, Fin.cons_succ]
    congr 1; funext a
    rw [PMF.bind_comm]

/-- INTERNAL: `List.mapM` of a constant computation as `ofFnM`. -/
theorem mapM_const_pmf {α β : Type} (p : PMF β) (xs : List α) :
    xs.mapM (fun _ => p) = PMF.map List.ofFn (ofFnM xs.length (fun _ => p)) := by
  induction xs with
  | nil => simp only [List.mapM_nil, List.length_nil, ofFnM_zero_pmf, PMF.pure_map, pmf_pure_eq, List.ofFn_zero]
  | cons a xs ih =>
    rw [List.mapM_cons, List.length_cons, ofFnM_succ_pmf, ih]
    simp only [pmf_bind_eq, pmf_pure_eq, map_eq_bind, PMF.bind_bind, PMF.pure_bind, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]

/-- INTERNAL: `mapM_const_pmf` with the length given separately. -/
theorem mapM_const_pmf' {α β : Type} (p : PMF β) (k : ℕ) (xs : List α) (hk : xs.length = k) :
    xs.mapM (fun _ => p) = PMF.map List.ofFn (ofFnM k (fun _ => p)) := by
  subst hk; exact mapM_const_pmf p xs

/-- INTERNAL: `List.mapM` over `List.ofFn R` as `ofFnM`. -/
theorem mapM_ofFn_pmf {α β : Type} (k : ℕ) (R : Fin k → α) (g : α → PMF β) :
    (List.ofFn R).mapM g = PMF.map List.ofFn (ofFnM k (fun j => g (R j))) := by
  induction k with
  | zero => simp only [List.ofFn_zero, List.mapM_nil, ofFnM_zero_pmf, PMF.pure_map, pmf_pure_eq]
  | succ k ih =>
    rw [List.ofFn_succ, List.mapM_cons, ofFnM_succ_pmf, ih]
    simp only [pmf_bind_eq, pmf_pure_eq, map_eq_bind, PMF.bind_bind, PMF.pure_bind, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]


/-- INTERNAL: expectation of a `ℝ≥0∞`-valued function under a PMF. -/
noncomputable def ex {α : Type} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

/-- INTERNAL: tower property for `ex`. -/
theorem ex_bind {α β : Type} (p : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    ex (p.bind g) f = ex p (fun a => ex (g a) f) := by
  unfold ex
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

/-- INTERNAL: expectation under a point mass. -/
theorem ex_pure {α : Type} (a : α) (f : α → ℝ≥0∞) : ex (PMF.pure a) f = f a := by
  unfold ex
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

/-- INTERNAL: expectation under a pushforward. -/
theorem ex_map {α β : Type} (φ : α → β) (p : PMF α) (f : β → ℝ≥0∞) :
    ex (PMF.map φ p) f = ex p (fun a => f (φ a)) := by
  rw [map_eq_bind, ex_bind]; simp only [ex_pure]

/-- INTERNAL: constants factor out of `ex` (left). -/
theorem ex_const_mul {α : Type} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ex p (fun a => c * f a) = c * ex p f := by
  unfold ex; rw [← ENNReal.tsum_mul_left]; congr 1; funext a; ring

/-- INTERNAL: constants factor out of `ex` (right). -/
theorem ex_mul_const {α : Type} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ex p (fun a => f a * c) = ex p f * c := by
  unfold ex; rw [← ENNReal.tsum_mul_right]; congr 1; funext a; ring

/-- INTERNAL: expectation of a product of coordinate functions under independent coordinates. -/
theorem ex_ofFnM_prod {α : Type} (k : ℕ) (f : Fin k → PMF α) (g : Fin k → α → ℝ≥0∞) :
    ex (ofFnM k f) (fun E => ∏ j, g j (E j)) = ∏ j, ex (f j) (g j) := by
  induction k with
  | zero => simp [ofFnM_zero_pmf, ex_pure]
  | succ k ih =>
    rw [ofFnM_succ_pmf, ex_bind, Fin.prod_univ_succ]
    simp only [ex_map, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ex_const_mul]
    rw [ih (fun i => f i.succ) (fun i => g i.succ), ex_mul_const]

/-- INTERNAL: Markov inequality for `PMF.toOuterMeasure`. -/
theorem markov_ex {α : Type} (p : PMF α) (S : Set α) (c : ℝ≥0∞) (f : α → ℝ≥0∞)
    (h : ∀ a ∈ S, c ≤ f a) : p.toOuterMeasure S * c ≤ ex p f := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]; gcongr; exact h a ha
  · rw [Set.indicator_of_notMem ha, zero_mul]; exact zero_le

/-- INTERNAL: `P[S] + P[Sᶜ] = 1`. -/
theorem toOuterMeasure_add_compl {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S + p.toOuterMeasure Sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  simp only [Set.indicator_self_add_compl_apply]
  exact p.tsum_coe

open Classical in
/-- INTERNAL: `E[4^{1_B}] = 1 + 3 P[B]`. -/
theorem ex_weight {α : Type} (p : PMF α) (B : Set α) :
    ex p (fun e => if e ∈ B then 4 else 1) = 1 + 3 * p.toOuterMeasure B := by
  unfold ex
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, ← p.tsum_coe, ← ENNReal.tsum_add, p.tsum_coe]
  congr 1; funext e
  by_cases he : e ∈ B
  · simp only [he, ite_true, Set.indicator_of_mem he]; ring
  · simp only [he, ite_false, Set.indicator_of_notMem he]; ring

open Classical in
/-- INTERNAL: Chernoff/Markov bound for the number of bad coordinates of an i.i.d. vector.
TEXLINE: sections/99_appendix.tex:654-660 -/
theorem iid_majority_bad {α : Type} (k : ℕ) (P : PMF α) (B : Set α) (q : ℝ) (hq : 0 ≤ q)
    (hB : P.toOuterMeasure B ≤ ENNReal.ofReal q) :
    (ofFnM k fun _ => P).toOuterMeasure
        {E | k ≤ 2 * (Finset.univ.filter fun j => E j ∈ B).card} * 2 ^ k ≤
      ENNReal.ofReal ((1 + 3 * q) ^ k) := by
  refine (markov_ex _ _ _ (fun E => ∏ j, (if E j ∈ B then (4 : ℝ≥0∞) else 1)) ?_).trans ?_
  · intro E hE
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    calc (2 : ℝ≥0∞) ^ k ≤ 2 ^ (2 * (Finset.univ.filter fun j => E j ∈ B).card) :=
          pow_le_pow_right₀ (by norm_num) hE
      _ = 4 ^ (Finset.univ.filter fun j => E j ∈ B).card := by rw [pow_mul]; norm_num
  · rw [ex_ofFnM_prod k (fun _ => P) (fun _ e => if e ∈ B then (4 : ℝ≥0∞) else 1)]
    simp only [ex_weight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
    refine pow_le_pow_left₀ zero_le ?_ _
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr

/-- INTERNAL: if strictly more than half of the entries lie in `[a, b]`, the (lower) median does. TEXLINE: sections/99_appendix.tex:350-352, 666-669 -/
theorem median_mem_of_majority (zs : List ℝ) (a b : ℝ)
    (h : zs.length < 2 * zs.countP (fun z => decide (a ≤ z ∧ z ≤ b))) :
    a ≤ median zs ∧ median zs ≤ b := by
  set p : ℝ → Bool := fun z => decide (a ≤ z ∧ z ≤ b) with hp
  set s := zs.mergeSort (fun a b : ℝ => decide (a ≤ b)) with hsdef
  have hsort : s.Pairwise (fun x y => decide (x ≤ y) = true) :=
    List.pairwise_mergeSort (fun x y z hxy hyz => by simp at *; linarith)
      (fun x y => by simpa using le_total x y) zs
  have hle : ∀ i j (hi : i < s.length) (hj : j < s.length), i ≤ j → s[i] ≤ s[j] := by
    intro i j hi hj hij
    rcases hij.lt_or_eq with hij | hij
    · have := List.pairwise_iff_getElem.mp hsort i j hi hj hij; simpa using this
    · subst hij; exact le_rfl
  have hlen : s.length = zs.length := List.length_mergeSort zs
  have hcount : s.countP p = zs.countP p := (List.mergeSort_perm zs _).countP_eq p
  have hcle : zs.countP p ≤ zs.length := List.countP_le_length
  set N := zs.length with hN
  have hNpos : 0 < N := by omega
  set m := (N - 1) / 2 with hm
  have hmN : m < s.length := by omega
  have hmed : median zs = s[m] := by
    unfold median; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmN]; rfl
  rw [hmed]
  have hsplit : ∀ k, s.countP p = (s.take k).countP p + (s.drop k).countP p := fun k => by
    rw [← List.countP_append, List.take_append_drop]
  constructor
  · by_contra hlt
    push Not at hlt
    have h0 : (s.take (m + 1)).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      rw [List.getElem_take]
      have hi' : i < m + 1 := by simp at hi; omega
      have := hle i m (by simp at hi; omega) hmN (by omega)
      simp [hp]; intro ha; linarith
    have h1 : (s.drop (m + 1)).countP p ≤ N - (m + 1) := by
      refine List.countP_le_length.trans ?_; simp [hlen]
    have := hsplit (m + 1)
    omega
  · by_contra hlt
    push Not at hlt
    have h0 : (s.drop m).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      rw [List.getElem_drop]
      have := hle m (m + i) hmN (by simp at hi; omega) (by omega)
      simp [hp]; intro _; linarith
    have h1 : (s.take m).countP p ≤ m := by
      refine List.countP_le_length.trans ?_; simp
    have := hsplit m
    omega

/-- INTERNAL: `List.countP` on `List.ofFn` is a `Finset` filter cardinality. -/
theorem countP_ofFn_eq_card (k : ℕ) (f : Fin k → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (List.ofFn f).countP (fun z => decide (p z)) = (Finset.univ.filter fun j => p (f j)).card := by
  rw [← Multiset.coe_countP, ← Fin.univ_val_map, Multiset.countP_map]
  rfl

/-- PAPER: sections/99_appendix.tex:669-695 — with `κ = ε/(6+ε)`, `(1 ± κ)^{-1} P ⊆ (1 ± ε) P`. -/
theorem kappa_interval {ε c z : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hc : 0 ≤ c)
    (h1 : c / (1 + ε / (6 + ε)) ≤ z) (h2 : z ≤ c / (1 - ε / (6 + ε))) :
    (1 - ε) * c ≤ z ∧ z ≤ (1 + ε) * c := by
  obtain ⟨he0, he1⟩ := hε
  have h6 : 0 < 6 + ε := by linarith
  have e1 : 1 + ε / (6 + ε) = (6 + 2 * ε) / (6 + ε) := by field_simp; ring
  have e2 : 1 - ε / (6 + ε) = 6 / (6 + ε) := by field_simp; ring
  rw [e1, div_div_eq_mul_div] at h1
  rw [e2, div_div_eq_mul_div] at h2
  constructor
  · refine le_trans ?_ h1
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hc he0.le, mul_nonneg (mul_nonneg hc he0.le) he0.le]
  · refine h2.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_nonneg hc he0.le]

/-- INTERNAL: `(25/16)^{n_u} ≤ δ 2^{n_u}` for `n_u = ⌈8 log(1/δ)⌉₊`, via `25/32 ≤ e^{-1/8}`. TEXLINE: sections/99_appendix.tex:656-663 -/
theorem nu_bound {δ : ℝ} (hδ : δ ∈ Set.Ioo (0:ℝ) 1) :
    (1 + 3 * (3 / 16 : ℝ)) ^ ⌈8 * Real.log (1 / δ)⌉₊ ≤ δ * 2 ^ ⌈8 * Real.log (1 / δ)⌉₊ := by
  obtain ⟨hd0, hd1⟩ := hδ
  set k := ⌈8 * Real.log (1 / δ)⌉₊
  have hk : 8 * Real.log (1 / δ) ≤ k := Nat.le_ceil _
  have hlog : Real.log (1 / δ) = - Real.log δ := by rw [one_div, Real.log_inv]
  have e1 : (25 / 32 : ℝ) ≤ Real.exp (-1 / 8) := by
    have := Real.add_one_le_exp (-1 / 8); linarith
  have e2 : (25 / 32 : ℝ) ^ k ≤ Real.exp (-1 / 8) ^ k := pow_le_pow_left₀ (by norm_num) e1 k
  rw [← Real.exp_nat_mul] at e2
  have e3 : Real.exp (k * (-1 / 8)) ≤ δ := by
    rw [← Real.exp_log hd0]; exact Real.exp_le_exp.mpr (by rw [hlog] at hk; linarith)
  have e4 : (1 + 3 * (3 / 16 : ℝ)) ^ k = (25 / 32) ^ k * 2 ^ k := by
    rw [← mul_pow]; norm_num
  rw [e4]
  exact mul_le_mul_of_nonneg_right (e2.trans e3) (by positivity)


end NFALM.Analysis
