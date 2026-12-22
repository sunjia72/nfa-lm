import NFALM.Model.Run

/-! Compute each backward layer once on fallback. The second component
stores the layers in the exact order in which the forward pass needs them.
One backward layer and its forward choice use an alphabet scan with at
most a state-by-state transition matrix per token. -/
namespace NFALM.Analysis
open Program
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Sym] [Fintype Q] [LinearOrder Q]

def backwardLayers (A : Constraint Sym Q) : ℕ → Finset Q × List (Finset Q)
  | 0 => (A.accept,[])
  | k+1 =>
    let (R,rs) := backwardLayers A k
    (Finset.univ.filter (fun q => ∃ a : Sym, (A.step q a ∩ R).Nonempty), R :: rs)

def walkLayers (A : Constraint Sym Q) : List (Finset Q) → Finset Q → List Sym
  | [], _ => []
  | R :: rs, S =>
    let C := Finset.univ.filter fun a : Sym => (A.evalFrom S [a] ∩ R).Nonempty
    if hC : C.Nonempty then
      let a := C.min' hC
      a :: walkLayers A rs (A.evalFrom S [a])
    else []

omit [LinearOrder Sym] in
theorem backwardLayers_spec (A : Constraint Sym Q) (k : ℕ) :
    (backwardLayers A k).1 = coReach A k ∧ (backwardLayers A k).2.length = k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp only [backwardLayers,ih.1,coReach,List.length_cons,ih.2,and_self]

def cachedCompletion (A : Constraint Sym Q) (k : ℕ) (S : Finset Q) :=
  walkLayers A (backwardLayers A k).2 S

theorem cachedCompletion_eq (A : Constraint Sym Q) (k : ℕ) (S : Finset Q) :
    cachedCompletion A k S = completion A k S := by
  unfold cachedCompletion
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [backwardLayers,walkLayers,(backwardLayers_spec A k).1,ih,completion]

#print axioms cachedCompletion_eq
end NFALM.Analysis
