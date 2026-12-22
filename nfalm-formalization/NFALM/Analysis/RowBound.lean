import NFALM.Analysis.SampleSupport
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section

theorem ex_le_support {Ω : Type} (P : PMF Ω) {f g : Ω → ℝ≥0∞}
    (hle : ∀ t ∈ P.support, f t ≤ g t) : ex P f ≤ ex P g := by
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : P t = 0
  · simp [ht]
  exact mul_le_mul_right (hle t ((PMF.mem_support_iff _ _).mpr ht)) _

theorem ex_sum_finite {Ω ι : Type} (P : PMF Ω) (I : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    ex P (fun t => ∑ i ∈ I, f i t) = ∑ i ∈ I, ex P (f i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ex_add,ih]

theorem expected_support_size {Ω α : Type} [DecidableEq α] (P : PMF Ω) (I : Finset α)
    (S : Ω → Finset α) (w : α → ℝ) (p : Ω → ℝ) (W κ : ℝ)
    (hk : κ ∈ Set.Ico (0:ℝ) 1) (hS : ∀ t ∈ P.support, S t ⊆ I)
    (hw : ∀ a ∈ I, 0 < w a) (hm : ∑ a ∈ I, w a ≤ W)
    (hp : ∀ t ∈ P.support, 0 < W → accurate κ W (p t))
    (hu : ∀ a ∈ I, ex P (fun t => normalizedHit (S t) a (p t * w a)) = 1) :
    ex P (fun t => ((S t).card : ℝ≥0∞)) ≤ ENNReal.ofReal (1+κ) := by
  by_cases hI : I.Nonempty
  case neg =>
    have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    refine le_trans (ex_le_support P (g := fun _ => 0) ?_) (by simp)
    intro t ht
    have hs := hS t ht
    simp [he] at hs
    simp [hs]
  have hW := (Finset.sum_pos hw hI).trans_le hm
  let C := (1+κ)/W
  have hc : 0 ≤ C := div_nonneg (by linarith [hk.1]) hW.le
  let f := fun a t => ENNReal.ofReal (C * w a) * normalizedHit (S t) a (p t * w a)
  refine le_trans (ex_le_support P (g := fun t => ∑ a ∈ I, f a t) ?_) ?_
  · intro t ht
    have hpt := hp t ht hW
    have hpos := (div_pos (sub_pos.mpr hk.2) hW).trans_le hpt.1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (f := fun a => f a t) (hS t ht))
    have hcard : ((S t).card : ℝ≥0∞) = ∑ _a ∈ S t, (1 : ℝ≥0∞) := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun a ha => ?_
    have hw' := hw a (hS t ht ha)
    have hwpos := mul_pos hpos hw'
    simp only [f,normalizedHit,ite_eq_left ha]
    rw [← ENNReal.ofReal_mul (mul_nonneg hc hw'.le),← div_eq_mul_inv]
    exact ENNReal.one_le_ofReal.mpr ((one_le_div hwpos).mpr
      (mul_le_mul_of_nonneg_right hpt.2 hw'.le))
  · rw [ex_sum_finite P I f]
    have he (a) (ha : a ∈ I) : ex P (f a) = ENNReal.ofReal (C * w a) := by
      unfold f
      rw [ex_const_mul,hu a ha,mul_one]
    rw [Finset.sum_congr rfl he, ← ENNReal.ofReal_sum_of_nonneg
      (fun a ha => mul_nonneg hc (hw a ha).le), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hm hc).trans_eq
      (div_mul_cancel₀ _ hW.ne'))

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem expected_row (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1)
    (l : ℕ) (_hl : l ∈ Finset.range (n+1)) (u : UState Q) (hu : u ∈ layer A n l)
    (b : Option (Fin h)) (hb : b ∈ labels h l) (r : ℕ) (hr : r ∈ Finset.range (par.ns * par.nt)) :
    ex (oracle A M n par) (fun t => (((t.1.1.node u b).S r).card : ℝ≥0∞)) ≤
      ENNReal.ofReal (1+par.kappa) := by
  let i : Fin (par.ns * par.nt) := ⟨r,Finset.mem_range.mp hr⟩
  unfold layer at hu
  split at hu
  · rename_i hlt
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    have hm := (mem_schedule_iff A n l q).mpr ⟨hlt,hq⟩
    apply expected_support_size (oracle A M n par) (atomSet A M n l q b)
      (fun t => (t.1.1.node (.mid l q) b).S r) (atomWeight M.toHMMParams b)
      (fun t => (t.1.1.node (.mid l q) b).p) (suffixMass A M (n-l) {q} b) par.kappa hk
    · intro t ht z hz
      exact (atomSet_mem A M n l q b z).mpr (oracle_sound A M n par t ht _ _ i z hz)
    · intro z hz
      exact ((atomSet_mem A M n l q b z).mp hz).positive
    · exact atomSet_mass A M n l q b
    · intro t ht
      exact (schedule_invariant A M n par hk _ Rep.init (List.Subset.refl _)
        (schedule_unique A n) (schedule_desc A n)
        ⟨fun _ => rfl,fun _ _ hx hn => (hn hx).elim⟩ t ht).1.2 l q hm (by simp) b hb
    · intro z hz
      exact unit_expectation A M n par hk i _ b z ((atomSet_mem A M n l q b z).mp hz) ⟨hm,hb⟩
  · split at hu <;> simp at hu
    subst u
    refine le_trans (ex_le_support _ (g := fun _ => 1) ?_) ?_
    · intro t ht
      rw [run_unchanged A M n par _ _ t ht .final (by simp) b]
      cases b <;> simp [Rep.init,Node.terminal,Node.default]
    · rw [ex_constant]
      exact ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right hk.1)

#print axioms expected_row
end
end NFALM.Analysis
