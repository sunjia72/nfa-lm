import NFALM.Analysis.Rates
import NFALM.Analysis.Uninterrupted

/-! Coupling the ordinary node update to its analysis-only correction.
Both processes draw the same expansion. Only the final thinning probability
can differ. Equality of restricted expectations expresses agreement for every
observable until the first correction. -/
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}
abbrev Batch (Sym : Type) (h : ℕ) := List (Finset (Atom Sym h))

def expand (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (ρ : ℝ) :
    PMF (Batch Sym h) :=
  (List.range (par.ns * par.nt)).mapM fun r => do
    let E := edges A M n l q b
    let child := fun e : Edge Sym Q h => s.node e.2.1 (some e.2.2)
    let cand := E.biUnion fun e => ((child e).S r).image fun z =>
      (e, (e.1 :: z.1, e.2.2 :: z.2))
    let kept ← pmfRandom.reduce cand fun ez => ρ * M.psi ez.1.1 b ez.1.2.2 / (child ez.1).p
    pure ((kept.filter fun ez => firstSucc A n l q ez.1.1 ez.2.1.tail = some ez.1.2.1).image Prod.snd)

def commonRate (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n l : ℕ)
    (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h))
    (he : (edges A M n l q b).Nonempty) : ℝ :=
  (edges A M n l q b).inf' he fun e => (s.node e.2.1 (some e.2.2)).p / M.psi e.1 b e.2.2

def batchMedian (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) :=
  median (blockMeans (fun r => (T.getD r ∅).card) par.ns par.nt ρ)

def finishNode (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) (p : ℝ) : PMF (Node ℝ Sym h) := do
  let S ← (List.range (par.ns * par.nt)).mapM fun r =>
    pmfRandom.reduce (T.getD r ∅) fun _ => p / ρ
  pure ⟨batchMedian par ρ T, p, fun r => S.getD r ∅⟩

theorem update_factor (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) :
    updateNode pmfRandom A M n par l q s b =
      if he : (edges A M n l q b).Nonempty then
        let ρ := commonRate A M n l q s b he
        (expand A M n par l q s b ρ).bind fun T =>
          finishNode par ρ T (tentative ρ (batchMedian par ρ T))
      else PMF.pure (s.node (.mid l q) b) := by
  unfold updateNode
  dsimp only
  split <;> rfl

omit [Fintype Sym] in
theorem finish_rate (par : Params ℝ) (ρ : ℝ) (T : Batch Sym h) (p : ℝ)
    (d : Node ℝ Sym h) (hd : d ∈ (finishNode par ρ T p).support) : d.p = p := by
  rw [finishNode, pmf_bind_eq, PMF.mem_support_bind_iff] at hd
  obtain ⟨w,_,hw⟩ := hd
  rw [pmf_pure_eq] at hw
  simp at hw
  subst d
  rfl

def oracleNode (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) : PMF (Node ℝ Sym h × Bool) :=
  if he : (edges A M.toHMMParams n l q b).Nonempty then
    let ρ := commonRate A M.toHMMParams n l q s b he
    let W := suffixMass A M (n-l) {q} b
    (expand A M.toHMMParams n par l q s b ρ).bind fun T =>
      let w := batchMedian par ρ T
      let ok := decide (accurate par.kappa W (tentative ρ w))
      (finishNode par ρ T (corrected par.kappa W ρ w)).map fun d => (d, ok)
  else PMF.pure (s.node (.mid l q) b, true)

theorem ex_support_congr {α : Type} (p : PMF α) {f g : α → ℝ≥0∞}
    (he : ∀ a ∈ p.support, f a = g a) : ex p f = ex p g := by
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ p.support
  · rw [he a h]
  · have hz : p a = 0 := not_ne_iff.mp fun h' => h ((PMF.mem_support_iff _ _).mpr h')
    simp [hz]

def nodeOK (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (d : Node ℝ Sym h) : Prop :=
  (edges A M.toHMMParams n l q b).Nonempty →
    accurate par.kappa (suffixMass A M (n-l) {q} b) d.p

theorem oracle_node_coupling (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h))
    (f : Node ℝ Sym h → ℝ≥0∞) :
    ex (updateNode pmfRandom A M.toHMMParams n par l q s b)
        (fun d => if nodeOK A M n par l q b d then f d else 0) =
      ex (oracleNode A M n par l q s b) (fun out => if out.2 then f out.1 else 0) := by
  rw [update_factor, oracleNode]
  split
  · rename_i he
    dsimp only
    rw [ex_bind, ex_bind]
    apply ex_support_congr
    intro T _
    rw [ex_map]
    let ρ := commonRate A M.toHMMParams n l q s b he
    let w := batchMedian par ρ T
    let W := suffixMass A M (n-l) {q} b
    change ex (finishNode par ρ T (tentative ρ w)) _ =
      ex (finishNode par ρ T (corrected par.kappa W ρ w))
        (fun d => if decide (accurate par.kappa W (tentative ρ w)) then f d else 0)
    by_cases hv : accurate par.kappa W (tentative ρ w)
    · simp only [corrected, hv, ite_true, decide_true]
      apply ex_support_congr
      intro d hd
      have hok : nodeOK A M n par l q b d := fun _ => by
        rw [finish_rate _ _ _ _ d hd]
        exact hv
      simp [hok]
    · simp only [hv, decide_false, Bool.false_eq_true, ite_false, ex_constant]
      refine (ex_support_congr _ (g := fun _ => 0) ?_).trans (ex_constant _ _)
      intro d hd
      have hno : ¬ nodeOK A M n par l q b d := fun ho => hv (by
        have h := ho he
        rw [finish_rate _ _ _ _ d hd] at h
        exact h)
      simp [hno]
  · rename_i he
    simp [ex_pure, nodeOK, he]

#print axioms oracle_node_coupling
end
end NFALM.Analysis
