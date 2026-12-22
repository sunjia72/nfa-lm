import NFALM.Model.Run

/-! The fixed-word union bound only pays for nonempty reachable layers.
This also covers NFAs whose runs all terminate before length n. -/
namespace NFALM.Analysis
open Program
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Q]

/-- Nonterminal query lengths that can contribute a positive weight. -/
def queryLayers (A : Constraint Sym Q) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun l => 0 < l ∧ l < n ∧ (layerStates A l).Nonempty

theorem queryLayers_card_le (A : Constraint Sym Q) (n : ℕ) :
    (queryLayers A n).card ≤ cardQu A n := by
  classical
  calc
    _ = ∑ _l ∈ queryLayers A n, 1 := by simp
    _ ≤ ∑ l ∈ queryLayers A n, (layer A n l).card := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨_, _, hlt, hne⟩ := Finset.mem_filter.mp hl
      rw [layer, ite_eq_left hlt]
      exact Finset.card_pos.mpr (hne.image _)
    _ ≤ cardQu A n := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem queryPairs_card_le (A : Constraint Sym Q) (n h : ℕ) :
    ((queryLayers A n) ×ˢ (Finset.univ : Finset (Fin h))).card ≤ h * cardQu A n := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  exact Nat.mul_le_mul_left h (queryLayers_card_le A n)

/-- Every state reached by a particular word occurs in its unrolled layer. -/
theorem evalFrom_subset_layerStates (A : Constraint Sym Q) (w : List Sym) :
    A.evalFrom {A.start} w ⊆ layerStates A w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [Constraint.evalFrom, layerStates]
  | append_singleton w a ih =>
    rw [List.length_append, List.length_singleton, layerStates]
    intro q hq
    simp only [Constraint.evalFrom, List.foldl_append, List.foldl_cons, List.foldl_nil] at hq
    obtain ⟨p, hp, hstep⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_biUnion.mpr ⟨p, ih hp, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hstep⟩⟩

omit [Fintype Sym] in
theorem evalFrom_empty (A : Constraint Sym Q) (w : List Sym) :
    A.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [Constraint.evalFrom] using ih

/-- A positive completion probability witnesses a reachable layer, even when
the automaton was not assumed to accept any word of the target length. -/
theorem mem_queryLayers_of_positive (A : Constraint Sym Q) {h : ℕ} (M : HMM Sym h)
    (n : ℕ) (w : List Sym) (hl : 0 < w.length) (hu : w.length < n)
    (hp : 0 < completionProb A M n w) : w.length ∈ queryLayers A n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl, hu, ?_⟩
  by_contra hempty
  have hreach : A.evalFrom {A.start} w = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp fun h => hempty (h.mono (evalFrom_subset_layerStates A w))
  have hno (s : List Sym) : w ++ s ∉ A.lang n := by
    have he : A.evalFrom {A.start} (w ++ s) = ∅ := by
      unfold Constraint.evalFrom
      rw [List.foldl_append]
      change A.evalFrom (A.evalFrom {A.start} w) s = ∅
      rw [hreach, evalFrom_empty]
    simp [Constraint.lang, he]
  simp [completionProb, hu.ne, Set.indicator_of_notMem (hno _)] at hp

open MeasureTheory

theorem budget_union {Ω ι : Type} (μ : OuterMeasure Ω) (I : Finset ι) (k : ℕ)
    (hc : I.card ≤ k) (E : ι → Set Ω)
    (hb : ∀ i ∈ I, μ (E i) ≤ ENNReal.ofReal (1 / (16 * (k:ℝ)))) :
    μ (⋃ i ∈ I, E i) ≤ ENNReal.ofReal (1 / 16) := by
  refine (measure_biUnion_finset_le I E).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hc' : (I.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
  rw [one_mul, mul_comm (16 : ℝ)]
  exact mul_le_mul_of_nonneg_right hc' (by norm_num)

/-- The union bound of Lemma 4, with the summation restricted to reachable layers.
No lower bound on the number of reachable states in terms of n is needed. -/
theorem query_union_le {Ω : Type} (μ : OuterMeasure Ω) (A : Constraint Sym Q) (n h : ℕ)
    (E : ℕ × Fin h → Set Ω)
    (hb : ∀ i ∈ (queryLayers A n) ×ˢ (Finset.univ : Finset (Fin h)),
      μ (E i) ≤ ENNReal.ofReal (1 / (16 * ((h * cardQu A n : ℕ) : ℝ)))) :
    μ (⋃ i ∈ (queryLayers A n) ×ˢ (Finset.univ : Finset (Fin h)), E i) ≤
      ENNReal.ofReal (1 / 16) := by
  exact budget_union μ _ _ (queryPairs_card_le A n h) E hb

end NFALM.Analysis
