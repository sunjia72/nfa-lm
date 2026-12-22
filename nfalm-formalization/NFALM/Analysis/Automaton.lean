import NFALM.Model.Prelude
import Mathlib.Computability.NFA

/-! The finite-set recognizer in the reference program has exactly the
language of the corresponding Mathlib NFA, restricted to length n. -/
namespace NFALM.Constraint
variable {Sym Q : Type}

def toNFA (A : Constraint Sym Q) : NFA Sym Q :=
  ⟨fun q a => (A.step q a : Set Q), {A.start}, A.accept⟩

theorem evalFrom_toNFA [DecidableEq Q] (A : Constraint Sym Q)
    (S : Finset Q) (w : List Sym) :
    (A.evalFrom S w : Set Q) = A.toNFA.evalFrom ↑S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    change (A.evalFrom (S.biUnion fun q => A.step q a) w : Set Q) = _
    rw [ih,NFA.evalFrom_cons]
    congr 1
    ext t
    simp [NFA.mem_stepSet,toNFA]

theorem lang_iff_accepts [DecidableEq Q] (A : Constraint Sym Q)
    (n : ℕ) (w : List Sym) :
    w ∈ A.lang n ↔ w.length = n ∧ w ∈ A.toNFA.accepts := by
  have he := A.evalFrom_toNFA {A.start} w
  rw [Finset.coe_singleton] at he
  rw [NFA.mem_accepts]
  change _ ↔ w.length = n ∧ ∃ t ∈ (A.accept : Set Q), t ∈ A.toNFA.evalFrom {A.start} w
  rw [← he]
  simp [lang,Finset.Nonempty,and_comm]

#print axioms lang_iff_accepts
end NFALM.Constraint
