import NFALM.Model.Program

/-! The cache row for a suffix is a vector of Boolean reachability indicators.
Prepending a token is a Boolean matrix-vector product. All statements hold for
every suffix, hence also after restricting the row set to the stored samples. -/
namespace NFALM.Interface
open Program
variable {Sym Q : Type} [LinearOrder Q]

def extendRow (A : Constraint Sym Q) (a : Sym) (row : Q → Bool) (q : Q) : Bool :=
  decide (∃ t ∈ A.step q a, row t = true)

def cacheRow (A : Constraint Sym Q) : List Sym → Q → Bool
  | [] => fun q => decide (q ∈ A.accept)
  | a :: w => extendRow A a (cacheRow A w)

theorem cacheRow_correct (A : Constraint Sym Q) (w : List Sym) (R : Finset Q) :
    (A.evalFrom R w ∩ A.accept).Nonempty ↔ ∃ q ∈ R, cacheRow A w q = true := by
  induction w generalizing R with
  | nil => simp [Constraint.evalFrom, Finset.Nonempty, cacheRow]
  | cons a w ih =>
    change (A.evalFrom (R.biUnion fun q => A.step q a) w ∩ A.accept).Nonempty ↔ _
    rw [ih]
    simp only [Finset.mem_biUnion, cacheRow, extendRow, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ⟨q,hq,ht⟩, h⟩
      exact ⟨q,hq,t,ht,h⟩
    · rintro ⟨q,hq,t,ht,h⟩
      exact ⟨t,⟨q,hq,ht⟩,h⟩

theorem cached_accepts (A : Constraint Sym Q) (n l : ℕ) (q : Q) (w : List Sym)
    (hl : l < n) (hw : l + w.length = n) :
    accepts A n (.mid l q) w = cacheRow A w q := by
  apply Bool.eq_iff_iff.mpr
  simp [accepts, hl, hw, cacheRow_correct]

def cachedFirst (R : Finset Q) (row : Q → Bool) : Option Q :=
  let C := R.filter fun q => row q = true
  if h : C.Nonempty then some (C.min' h) else none

theorem cached_firstIn (A : Constraint Sym Q) (n l : ℕ) (R : Finset Q) (w : List Sym)
    (hl : l < n) (hw : l + w.length = n) :
    firstIn A n l R w = cachedFirst R (cacheRow A w) := by
  unfold firstIn cachedFirst
  simp_rw [fun q => cached_accepts A n l q w hl hw]

theorem cached_firstSucc (A : Constraint Sym Q) (n l : ℕ) (q : Q) (a : Sym) (w : List Sym)
    (hl : l+1 < n) (hw : l+1 + w.length = n) :
    firstSucc A n l q a w = (cachedFirst (A.step q a) (cacheRow A w)).map (UState.mid (l+1)) := by
  unfold firstSucc cachedFirst
  rw [ite_eq_left hl]
  simp_rw [fun t => cached_accepts A n (l+1) t w hl hw]
  split <;> simp_all

theorem cached_terminal (A : Constraint Sym Q) (n l : ℕ) (q : Q) (a : Sym) (hl : l+1 = n) :
    firstSucc A n l q a [] =
      if cacheRow A [a] q then some UState.final else none := by
  have he : cacheRow A [a] q = true ↔ (A.step q a ∩ A.accept).Nonempty := by
    simp [cacheRow, extendRow, Finset.Nonempty]
  by_cases h : (A.step q a ∩ A.accept).Nonempty <;>
    simp [firstSucc, succ, accepts, hl, h, he]

#print axioms cached_firstSucc
end NFALM.Interface
