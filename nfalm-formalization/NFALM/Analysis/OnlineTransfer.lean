import NFALM.Analysis.Canonical
import NFALM.Analysis.Query

namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

def onlineBatch (A : Constraint Sym Q) (n : ℕ) (par : Params ℝ) (l : ℕ)
    (R B : Finset Q) (s : Rep Q ℝ Sym h) (b : Fin h) (ρ : ℝ) : PMF (Batch Sym h) :=
  (List.range (par.ns * par.nt)).mapM fun r => do
    let cand : Finset (Q × Atom Sym h) :=
      B.biUnion fun q => ((s.node (.mid l q) (some b)).S r).image fun z => (q,z)
    let kept ← pmfRandom.reduce cand fun qz => ρ / (s.node (.mid l qz.1) (some b)).p
    pure ((kept.filter fun qz => firstIn A n l R qz.2.1 = some qz.1).image Prod.snd)

theorem cell_batch [Fintype Sym] (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (par : Params ℝ) (x : List Sym) (R : Finset Q) (s : Rep Q ℝ Sym h)
    (b : Fin h) (hB : (R.filter fun q => (edges A M n x.length q (some b)).Nonempty).Nonempty) :
    let B := R.filter fun q => (edges A M n x.length q (some b)).Nonempty
    let ρ := B.inf' hB fun q => (s.node (.mid x.length q) (some b)).p
    cell A M n par x R s b =
      (onlineBatch A n par x.length R B s b ρ).map (batchMedian par ρ) := by
  rw [cell, dite_eq_left hB]
  rfl

theorem online_product (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (par : Params ℝ) (l : ℕ) (R B : Finset Q) (s : Rep Q ℝ Sym h)
    (b : Fin h) (hB : B.Nonempty)
    (hp : ∀ q ∈ B, 0 < (s.node (.mid l q) (some b)).p)
    (F : Fin (par.ns * par.nt) → Finset (Atom Sym h)) (sel : Atom Sym h → Q)
    (hf : ∀ i, ∀ z ∈ F i, sel z ∈ B ∧ firstIn A n l R z.1 = some (sel z) ∧
      0 < atomWeight M (some b) z) :
    let child := fun q => s.node (.mid l q) (some b)
    let ρ := B.inf' hB fun q => (child q).p
    ex (onlineBatch A n par l R B s b ρ) (fun T =>
      ∏ i, ∏ z ∈ F i, normalizedHit (T.getD i.val ∅) z (ρ * atomWeight M (some b) z)) =
      ∏ i, ∏ z ∈ F i, normalizedHit ((child (sel z)).S i.val) z
        ((child (sel z)).p * atomWeight M (some b) z) := by
  intro child ρ
  let w := atomWeight M (some b)
  have hr : 0 < ρ := (Finset.lt_inf'_iff hB).mpr hp
  unfold onlineBatch
  rw [row_product _ _ ∅ (fun i T => ∏ z ∈ F i, normalizedHit T z (ρ * w z))]
  refine Finset.prod_congr rfl fun i _ => ?_
  let C := B.biUnion fun q => ((child q).S i.val).image fun z => (q,z)
  let project := fun T : Finset (Q × Atom Sym h) =>
    (T.filter fun j => firstIn A n l R j.2.1 = some j.1).image Prod.snd
  let copy := fun z => (sel z,z)
  have hi : Function.Injective copy := fun _ _ he => congrArg Prod.snd he
  simp only [pmf_bind_eq, pmf_pure_eq, ex_bind, ex_pure]
  refine Eq.trans (project_transfer C (fun j => ρ / (child j.1).p) project (F i)
    copy id hi.injOn (fun j => (child j.1).p * w j.2) (fun j => ρ * w j.2)
    (fun T _ z hz => query_dedup_mem A n l R T z _ (hf i z hz).2.1) ?_) ?_
  · intro z hz _
    obtain ⟨hb,_,hw⟩ := hf i z hz
    have hle : ρ ≤ (child (sel z)).p := Finset.inf'_le (fun q => (child q).p) hb
    exact ⟨mul_pos hr hw,mul_le_mul_of_nonneg_right hle hw.le,
      (mul_div_mul_right _ _ hw.ne').symm⟩
  · refine Finset.prod_congr rfl fun z hz => ?_
    simp [normalizedHit,C,copy,(hf i z hz).1,w]

#print axioms cell_batch
#print axioms online_product
end
end NFALM.Analysis
