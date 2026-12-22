import NFALM.Analysis.PathInvariant
import NFALM.Analysis.BlockStep
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section
variable {Sym : Type} {h : ℕ}

def vector (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) (b : Fin par.nt) :=
  ((∑ r ∈ Finset.Ico (par.ns*b.val) (par.ns*(b.val+1)), (T.getD r ∅).card : ℕ) : ℝ) /
    ((par.ns : ℝ) * ρ)

theorem median_vector (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) :
    median (List.ofFn (vector par ρ T)) = batchMedian par ρ T := by
  have he : List.range par.nt = List.ofFn (fun i : Fin par.nt => i.val) := by
    apply List.ext_getElem <;> simp
  rw [batchMedian,blockMeans,he,List.map_ofFn]
  rfl

variable [DecidableEq Sym]
def batchHit (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) (w : Atom Sym h → ℝ)
    (z : Row par × Atom Sym h) :=
  (normalizedHit (T.getD z.1.val ∅) z.2 (ρ * w z.2)).toReal

theorem batch_count (par : Params ℝ) (ρ : ℝ) (hr : 0 < ρ) (T : Batch Sym h)
    (w : Atom Sym h → ℝ) (U : Finset (Atom Sym h))
    (hw : ∀ z ∈ U, 0 < w z) (r : Row par) (hs : T.getD r.val ∅ ⊆ U) :
    ∑ z ∈ U, w z * batchHit par ρ T w (r,z) = ((T.getD r.val ∅).card : ℝ) / ρ := by
  rw [← Finset.sum_subset hs]
  · refine Eq.trans (Finset.sum_congr rfl (g := fun _ => ρ⁻¹) ?_) ?_
    · intro z hz
      have hp := hw z (hs hz)
      simp only [batchHit,normalizedHit,ite_eq_left hz,ENNReal.toReal_ofReal (by positivity :
        0 ≤ (ρ * w z)⁻¹)]
      field_simp
    · simp [div_eq_mul_inv]
  · intro z _ hz
    simp only [batchHit,normalizedHit,ite_eq_right hz,ENNReal.toReal_zero,mul_zero]

theorem batch_sum (par : Params ℝ) (ρ : ℝ) (hr : 0 < ρ) (T : Batch Sym h)
    (w : Atom Sym h → ℝ) (U : Finset (Atom Sym h))
    (hw : ∀ z ∈ U, 0 < w z) (hs : ∀ r : Row par, T.getD r.val ∅ ⊆ U)
    (hn : 0 < par.ns) (b : Fin par.nt) :
    ∑ z ∈ rows par b ×ˢ U, w z.2 * batchHit par ρ T w z = par.ns * vector par ρ T b := by
  rw [Finset.sum_product]
  simp_rw [fun r => batch_count par ρ hr T w U hw r (hs r)]
  rw [← Finset.sum_div,vector,← rows_image par b,Finset.sum_image Fin.val_injective.injOn,
    Nat.cast_sum]
  field_simp

theorem batch_product (par : Params ℝ) (ρ : ℝ) (hr : 0 < ρ) (T : Batch Sym h)
    (w : Atom Sym h → ℝ) (U : Finset (Atom Sym h))
    (hw : ∀ z ∈ U, 0 < w z) (hs : ∀ r : Row par, T.getD r.val ∅ ⊆ U)
    (hn : 0 < par.ns) (B : Finset (Fin par.nt)) (W : ℝ) :
    blockProduct par B U w (fun _ => 0) W (batchHit par ρ T w) =
      ENNReal.ofReal ((par.ns : ℝ)^2) ^ B.card *
        ∏ b ∈ B, ENNReal.ofReal ((vector par ρ T b - W)^2) := by
  unfold blockProduct
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  simp only [potential,batch_sum par ρ hr T w U hw hs hn,zero_mul,Finset.sum_const_zero,add_zero]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← ENNReal.ofReal_mul (by positivity),← mul_pow,mul_sub]

theorem batch_witness {Ω Λ : Type} (P : PMF Ω) (K : Ω → PMF (Batch Sym h))
    (par : Params ℝ) (hk : par.kappa < 1) (hn : 0 < par.ns) (n : ℕ)
    (ρ : Ω → ℝ) (hr : ∀ s ∈ P.support, 0 < ρ s)
    (w : Atom Sym h → ℝ) (U : Finset (Atom Sym h)) (W : ℝ)
    (hw : ∀ z ∈ U, 0 < w z)
    (hs : ∀ s ∈ P.support, ∀ T ∈ (K s).support, ∀ r : Row par, T.getD r.val ∅ ⊆ U)
    (Q : PMF Λ) (score : Λ → ℝ)
    (he : (P.bind fun s => (K s).map (batchMedian par (ρ s))) = Q.map score)
    (hm : ∀ B : Finset (Fin par.nt), ex P (fun s => ex (K s) fun T =>
      blockProduct par B U w (fun _ => 0) W (batchHit par (ρ s) T w)) ≤
      momentBudget par n W B.card) :
    MomentWitness Q n par W score := by
  refine ⟨P.bind fun s => (K s).map (vector par (ρ s)),?_,?_⟩
  · simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,median_vector,he]
  intro B
  let c := ENNReal.ofReal ((par.ns : ℝ)^2)
  have hc : c ≠ 0 := by unfold c; positivity
  have ht : c ≠ ∞ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero B.card hc) (ENNReal.pow_ne_top ht)).mp
  rw [← ex_const_mul,ex_bind]
  refine le_trans (ex_support_congr _ ?_).le ((hm B).trans_eq ?_)
  · intro s hP
    rw [ex_map]
    exact ex_support_congr _ fun T hT => (batch_product par _ (hr s hP) T w U hw
      (hs s hP T hT) hn B W).symm
  · unfold momentBudget c
    rw [← mul_pow,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hh := sub_pos.mpr hk
    field_simp

#print axioms batch_witness
end
end NFALM.Analysis
