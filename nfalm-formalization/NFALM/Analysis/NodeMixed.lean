import NFALM.Analysis.Mixed
import NFALM.Analysis.NodeMoment

namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section

variable {α : Type} [DecidableEq α] {k : ℕ}
def rowSlice (F : Finset (Fin k × α)) (r : Fin k) :=
  (F.filter fun a => a.1 = r).image Prod.snd

theorem rowSlice_mem (F : Finset (Fin k × α)) (r : Fin k) (a : α) :
    a ∈ rowSlice F r ↔ (r,a) ∈ F := by
  simp [rowSlice]

theorem rowSlice_product (F : Finset (Fin k × α)) (g : Fin k → α → ℝ≥0∞) :
    (∏ r, ∏ a ∈ rowSlice F r, g r a) = ∏ z ∈ F, g z.1 z.2 := by
  refine Eq.trans ?_ (Finset.prod_fiberwise F Prod.fst (fun z => g z.1 z.2))
  refine Finset.prod_congr rfl fun r _ => ?_
  unfold rowSlice
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.mp hz).2]
  · intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

abbrev Coordinate (par : Params ℝ) (Sym Q : Type) (h : ℕ) :=
  Fin (par.ns * par.nt) × Branch Sym Q h

def newValue (M : HMM Sym h) (par : Params ℝ) (b : Option (Fin h))
    (d : Node ℝ Sym h × Bool) (i : Coordinate par Sym Q h) :=
  (branchHit M.toHMMParams b i.1 i.2 d).toReal

def previousValue (M : HMM Sym h) (par : Params ℝ) (s : Rep Q ℝ Sym h)
    (i : Coordinate par Sym Q h) := (oldHit M.toHMMParams s i.1 i.2).toReal

def ceilingValue (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (i : Coordinate par Sym Q h) :=
  suffixMass A M (n-l) {q} b / ((1-par.kappa) * atomWeight M.toHMMParams b (tagged i.2).2)

theorem coordinate_prod (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (hE : (edges A M.toHMMParams n l q b).Nonempty) (F : Finset (Coordinate par Sym Q h))
    (hf : ∀ i ∈ F, legalBranch A M n l q b i.2) :
    ex (oracleNode A M n par l q s b) (fun d =>
      ∏ i ∈ F, ENNReal.ofReal (newValue M par b d i)) =
      ∏ i ∈ F, ENNReal.ofReal (previousValue M par s i) := by
  have he := oracle_node_product A M n par hk l hl q s b hr hE (rowSlice F)
    (fun r j hj => hf (r,j) ((rowSlice_mem F r j).mp hj))
  have hx (d) (i : Coordinate par Sym Q h) :
      ENNReal.ofReal (newValue M par b d i) = branchHit M.toHMMParams b i.1 i.2 d :=
    ENNReal.ofReal_toReal (scoreAtom_finite _ _ _ _ _)
  have hm (i : Coordinate par Sym Q h) :
      ENNReal.ofReal (previousValue M par s i) = oldHit M.toHMMParams s i.1 i.2 :=
    ENNReal.ofReal_toReal (scoreAtom_finite _ _ _ _ _)
  simp only [hx,hm]
  simp only [rowSlice_product] at he
  exact he

theorem node_mixed {β : Type} (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (hE : (edges A M.toHMMParams n l q b).Nonempty)
    (B : Finset β) (J : β → Finset (Coordinate par Sym Q h))
    (hf : ∀ i ∈ B.biUnion J, legalBranch A M n l q b i.2)
    (w : β → Coordinate par Sym Q h → ℝ)
    (c : β → ℝ) (L : β → (Coordinate par Sym Q h → ℝ) → ℝ)
    (hd : ∀ a ∈ B, ∀ d ∈ B, a ≠ d → Disjoint (J a) (J d))
    (ha : ∀ a ∈ B, AffineTest (J a) (L a))
    (hL : ∀ t ∈ (oracleNode A M n par l q s b).support, ∀ a ∈ B, 0 ≤ L a (newValue M par b t)) :
    let μ := previousValue M par s
    let C := ceilingValue A M n par l q b
    ex (oracleNode A M n par l q s b) (fun t => ENNReal.ofReal (∏ a ∈ B,
      (((∑ i ∈ J a, w a i * newValue M par b t i) - c a)^2 + L a (newValue M par b t)))) ≤
      ENNReal.ofReal (∏ a ∈ B, (quadraticBound (J a) (w a) C (c a) μ + L a μ)) := by
  apply mixed_step _ (finite_node A M n par l q s b) _ _ _ _ _ _ _ _ hd ha hL
  · intro t ht i hi
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    have hj := hf i hi
    have hcap := branch_cap A M n par hk l hl q s b hr i.1 i.2 hj t ht
    have hz : 0 < atomWeight M.toHMMParams b (tagged i.2).2 := by
      simpa [atomWeight,tagged,prependAtom,HMMParams.pathWeight] using
        mul_pos (productive_edge A M n l q b i.2.1 hj.1).1 hj.2.2
    have hpos := div_nonneg (suffixMass_nonneg A M (n-l) {q} b)
      (mul_nonneg (sub_nonneg.mpr hk.2.le) hz.le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap).trans_eq (ENNReal.toReal_ofReal hpos)
  · exact fun _ _ => ENNReal.toReal_nonneg
  · exact fun F hF => coordinate_prod A M n par hk l hl q s b hr hE F (fun i hi => hf i (hF hi))

#print axioms node_mixed
end
end NFALM.Analysis
