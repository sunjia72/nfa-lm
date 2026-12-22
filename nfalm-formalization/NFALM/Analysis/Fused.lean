import NFALM.Model.Run

/-! Token weight construction for the indexed decoder. The unit-cost model
stores a fixed indexing of the alphabet and its traversal order. A scan
over the candidate estimates fills a dense vector and accumulates the
normalizer. A sampler can read each weight by symbol in constant time. -/
namespace NFALM.Analysis
open Program
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

/-- A dense weight vector indexed by the fixed alphabet bijection. -/
def weightAt (v : Vector ℝ (Fintype.card Sym)) (a : Sym) : ℝ :=
  v[(Fintype.equivFin Sym a).val]

/-- The accumulator subtracts the old slot so the identity also holds for
repeated keys. The actual alphabet traversal visits each slot once.
Processing the tail first implements the first-occurrence convention. -/
def fusedScores (lm : Sym → ℝ) : List (Sym × ℝ) → Vector ℝ (Fintype.card Sym) × ℝ
  | [] => (Vector.replicate _ 0, 0)
  | (a,z) :: es =>
    let (v,t) := fusedScores lm es
    let i := Fintype.equivFin Sym a
    let w := lm a * z
    (v.set i.val w i.isLt, w + (t - v[i.val]))

theorem weightAt_set (v : Vector ℝ (Fintype.card Sym)) (a b : Sym) (w : ℝ) :
    weightAt (v.set (Fintype.equivFin Sym a).val w) b =
      if a = b then w else weightAt v b := by
  classical
  unfold weightAt
  rw [Vector.getElem_set]
  simp [Fin.val_inj]

theorem fusedScores_at (lm : Sym → ℝ) (es : List (Sym × ℝ)) (a : Sym) :
    weightAt (fusedScores lm es).1 a = lm a * (es.lookup a).getD 0 := by
  induction es with
  | nil => simp [fusedScores,weightAt]
  | cons e es ih =>
    obtain ⟨b,z⟩ := e
    by_cases h : a = b
    · subst b
      simp [fusedScores,weightAt_set]
    · simp [fusedScores,weightAt_set,ih,List.lookup_cons,
        show (a == b) = false from beq_eq_false_iff_ne.mpr h,Ne.symm h]

theorem fusedScores_sum (lm : Sym → ℝ) (es : List (Sym × ℝ)) :
    (fusedScores lm es).2 = ∑ a : Sym, weightAt (fusedScores lm es).1 a := by
  induction es with
  | nil => simp [fusedScores,weightAt]
  | cons e es ih =>
    obtain ⟨b,z⟩ := e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at ih ⊢
    simp only [fusedScores,weightAt_set,ite_true,ih]
    change _ + (_ + _ - weightAt (fusedScores lm es).1 b) = _
    rw [add_sub_cancel_left]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp ha).1)]

def fusedLoop (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (st : PreState Q ℝ Sym h)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) : ℕ → List Sym → PMF (List Sym)
  | 0, x => pure x
  | k+1, x => do
    let syms := (Finset.univ : Finset Sym).sort (· ≤ ·)
    let es ← syms.mapM fun a => do
      let z ← compute pmfRandom A M.toHMMParams n st (x ++ [a])
      pure (a,z)
    let (v,t) := fusedScores (lm x) es
    if t = 0 then pure (x ++ completion A (n - x.length) (A.evalFrom {A.start} x))
    else do
      let a ← draw (weightAt v)
      fusedLoop A M n st draw lm k (x ++ [a])

def fusedGenerate (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) : PMF (List Sym) :=
  (precompute pmfRandom Real.log A M.toHMMParams n ε δ).bind fun st =>
    fusedLoop A M n st draw lm n []

theorem fusedLoop_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (st : PreState Q ℝ Sym h)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) (k : ℕ) (x : List Sym) :
    fusedLoop A M n st draw lm k x =
      generate.loop pmfRandom draw A M.toHMMParams n lm st (Finset.univ.sort (· ≤ ·)) k x := by
  induction k generalizing x with
  | zero => rw [fusedLoop,generate.loop]
  | succ k ih =>
    rw [fusedLoop,generate.loop]
    congr 1
    funext es
    dsimp only
    have hw := funext (fusedScores_at (lm x) es)
    rw [fusedScores_sum,hw,← List.sum_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
    simp only [ih]

theorem fusedGenerate_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) :
    fusedGenerate A M n ε δ draw lm =
      generate pmfRandom draw Real.log A M.toHMMParams n ε δ lm := by
  simp only [fusedGenerate,fusedLoop_eq,generate]
  rfl

#print axioms fusedGenerate_eq
end
end NFALM.Analysis
