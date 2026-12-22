import NFALM.Analysis.OracleInvariant

namespace NFALM.Analysis
open Program MeasureTheory
open scoped Classical ENNReal
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Q] {h : ℕ}

def checks (A : Constraint Sym Q) (n h : ℕ) : Finset (ℕ × Q × Option (Fin h)) :=
  (Finset.range n).biUnion fun l =>
    (layerStates A l ×ˢ (labels h l).toFinset).image fun z => (l,z)

theorem count_checks (A : Constraint Sym Q) (n h : ℕ) (hh : 0 < h) :
    (checks A n h).card ≤ h * cardQu A n := by
  unfold checks cardQu
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  refine Finset.card_biUnion_le.trans (le_trans (Finset.sum_le_sum ?_) le_self_add)
  intro l hl
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, layer, ite_eq_left (Finset.mem_range.mp hl),
    Finset.card_image_of_injective _ (show Function.Injective (UState.mid l : Q → _) from
      fun _ _ he => (UState.mid.inj he).2), Nat.mul_comm]
  apply Nat.mul_le_mul_right
  refine (List.toFinset_card_le _).trans ?_
  unfold labels
  split <;> simp; omega

theorem check_mem (A : Constraint Sym Q) (n h l : ℕ) (q : Q) (b : Option (Fin h)) :
    (l,q,b) ∈ checks A n h ↔ (l,q) ∈ schedule A n ∧ b ∈ labels h l := by
  simp [checks, mem_schedule_iff, and_assoc]

theorem pmf_mono_support {Ω : Type} (p : PMF Ω) {S T : Set Ω}
    (h : ∀ ω ∈ p.support, ω ∈ S → ω ∈ T) : p.toOuterMeasure S ≤ p.toOuterMeasure T := by
  rw [← ex_flag, ← ex_flag]
  apply ENNReal.tsum_le_tsum
  intro ω
  by_cases hw : ω ∈ p.support
  · by_cases hs : ω ∈ S <;> simp [flag, hs, h ω hw]
  · have hz : p ω = 0 := not_ne_iff.mp fun hm => hw ((PMF.mem_support_iff _ _).mpr hm)
    simp [hz]

variable [DecidableEq Sym]
abbrev CorrectedOutcome (Q Sym : Type) (h : ℕ) := (Rep Q ℝ Sym h × ℕ) × Bool

noncomputable def oracle (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ) :=
  oracleRun A M n par (schedule A n) Rep.init

theorem state_union (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hh : 0 < h) (hk : par.kappa ∈ Set.Ico (0:ℝ) 1)
    (hm : ∀ l q b, (l,q,b) ∈ checks A n h →
      (oracle A M n par).toOuterMeasure {ω | missedAt A M n par ω.1.1 l q b} ≤
      ENNReal.ofReal (1 / (16 * ((h * cardQu A n : ℕ) : ℝ)))) :
    (oracle A M n par).toOuterMeasure {ω | ω.2 = false} ≤ ENNReal.ofReal (1/16) := by
  let E := fun z : ℕ × Q × Option (Fin h) =>
    {ω : CorrectedOutcome Q Sym h | missedAt A M n par ω.1.1 z.1 z.2.1 z.2.2}
  refine le_trans (pmf_mono_support _ ?_) (budget_union _ _ _ (count_checks A n h hh) E
    (fun z hz => hm _ _ _ hz))
  intro ω hω hbad
  have hp : processed A M n par Rep.init (schedule A n) := by
    exact ⟨fun _ => rfl,fun _ _ hm hn => (hn hm).elim⟩
  obtain ⟨⟨l,q⟩,hs,b,hb,he⟩ := (schedule_invariant A M n par hk _ Rep.init
    (List.Subset.refl _) (schedule_unique A n) (schedule_desc A n) hp ω hω).2 hbad
  exact Set.mem_iUnion.mpr ⟨(l,q,b), Set.mem_iUnion.mpr
    ⟨(check_mem A n h l q b).mpr ⟨hs,hb⟩,he⟩⟩

#print axioms state_union
/-- A block distribution with the correct median law and all mixed second
moments from the weighted block intersection lemma. The vector is retained
only for analysis. The program stores the median, not the block history. -/
def MomentWitness {Ω : Type} (P : PMF Ω) (n : ℕ) (par : Params ℝ)
    (W : ℝ) (score : Ω → ℝ) : Prop :=
  ∃ D : PMF (Fin par.nt → ℝ),
    D.map (fun z => median (List.ofFn z)) = P.map score ∧
    ∀ F : Finset (Fin par.nt),
      ex D (fun z => ∏ t ∈ F, ENNReal.ofReal ((z t - W)^2)) ≤
        ENNReal.ofReal (((n : ℝ) + 1) * W^2 / ((1-par.kappa) * par.ns)) ^ F.card

theorem state_estimates_of_moments (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hh : 0 < h)
    (hm : ∀ l q b, (l,q,b) ∈ checks A n h → 0 < suffixMass A M (n-l) {q} b →
      let par := params Real.log ε δ n h (cardQu A n)
      MomentWitness (oracle A M n par) n par (suffixMass A M (n-l) {q} b)
        (fun ω => (ω.1.1.node (.mid l q) b).What)) :
    (oracle A M n (params Real.log ε δ n h (cardQu A n))).toOuterMeasure
      {ω | ω.2 = false} ≤ ENNReal.ofReal (1/16) := by
  let par := params Real.log ε δ n h (cardQu A n)
  have hk : par.kappa ∈ Set.Ico (0:ℝ) 1 := by
    have he0 := he.1
    change ε / (6+ε) ∈ Set.Ico (0:ℝ) 1
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  apply state_union A M n par hh hk
  intro l q b hmem
  let W := suffixMass A M (n-l) {q} b
  by_cases hw : 0 < W
  · obtain ⟨D,hd,hF⟩ := hm l q b hmem hw
    let bad := {w : ℝ | ¬ within par.kappa W w}
    have heq := congrArg (fun p : PMF ℝ => p.toOuterMeasure bad) hd
    simp only [PMF.toOuterMeasure_map_apply] at heq
    have hq : 0 < cardQu A n := by
      unfold cardQu
      rw [Finset.sum_range_succ]
      simp [layer]
    have hb := median_tail_of_moments D n h (cardQu A n) ε δ W he hw (Nat.mul_pos hh hq) id hF
    refine le_trans (measure_mono ?_) (heq.symm.le.trans hb)
    exact fun _ hω => hω.2
  · have hz : {ω : CorrectedOutcome Q Sym h | missedAt A M n par ω.1.1 l q b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hω => hw hω.1
    rw [hz]; simp

#print axioms state_estimates_of_moments
end NFALM.Analysis
