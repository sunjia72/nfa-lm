import NFALM.Analysis.Incremental
import NFALM.Analysis.OnlineCost

/-!
Materialize productivity in order of increasing remaining length, with
one dense Boolean vector per nonterminal layer. A state index is a pair
of an original NFA state and a hidden label, including the start label.
The terminal answer is constant and needs no stored entry.
-/
namespace NFALM.Analysis
open Program
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

abbrev ProductRow (Q : Type) [Fintype Q] (h : ℕ) :=
  Vector Bool (Fintype.card (Q × Option (Fin h)))

structure ProductivityTable (Q : Type) [Fintype Q] (h : ℕ) where
  rows : Array (ProductRow Q h)

/-- Row k stores answers for remaining length k+1. Querying a nonterminal
with zero steps left fails. The out-of-range default is unused at legal queries. -/
def lookupProductive (T : ProductivityTable Q h) : ℕ → UState Q → Option (Fin h) → Bool
  | _, .final, _ => true
  | 0, .mid _ _, _ => false
  | k+1, .mid _ q, b =>
    match T.rows[k]? with
    | none => false
    | some row => row[(Fintype.equivFin (Q × Option (Fin h)) (q,b)).val]

def productivityCell (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n l k : ℕ)
    (T : ProductivityTable Q h) (q : Q) (b : Option (Fin h)) : Bool :=
  decide (∃ a : Sym, ∃ u ∈ Program.succ A n l q a, ∃ b' : Fin h,
    0 < M.psi a b b' ∧ lookupProductive T k u (some b') = true)

def nextProductRow (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n k : ℕ)
    (T : ProductivityTable Q h) : ProductRow Q h :=
  Vector.ofFn fun i =>
    let x := (Fintype.equivFin (Q × Option (Fin h))).symm i
    productivityCell A M n (n-(k+1)) k T x.1 x.2

/-- Build the first d layers starting from the terminal. Only the query
for remaining length k is used to build the next layer k+1. -/
def productivityRows (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) :
    ℕ → ProductivityTable Q h
  | 0 => ⟨#[]⟩
  | k+1 =>
    let T := productivityRows A M n k
    ⟨T.rows.push (nextProductRow A M n k T)⟩

def productivityTable (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) :=
  productivityRows A M n n

theorem productivityRows_size (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n d : ℕ) :
    (productivityRows A M n d).rows.size = d := by
  induction d <;> simp_all [productivityRows]

/-- No other table entries are needed to extend the current row.
For k=0 even the predecessor is unnecessary. -/
theorem nextProductRow_local (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n k : ℕ)
    (T U : ProductivityTable Q h) (he : ∀ i, k = i+1 → T.rows[i]? = U.rows[i]?) :
    nextProductRow A M n k T = nextProductRow A M n k U := by
  have ht : lookupProductive T k = lookupProductive U k := by
    funext u b
    cases k with
    | zero => cases u <;> rfl
    | succ i => cases u <;> simp [lookupProductive,he i rfl]
  simp only [nextProductRow,productivityCell,ht]

def atRemaining (n k : ℕ) : UState Q → Prop
  | .final => True
  | .mid l _ => l+k = n

omit [Fintype Sym] [Fintype Q] in
theorem child_remaining (A : Constraint Sym Q) (n l k : ℕ) (q : Q) (a : Sym)
    (hl : l+k+1 = n) (u : UState Q) (hu : u ∈ Program.succ A n l q a) :
    atRemaining n k u := by
  unfold Program.succ at hu
  split at hu
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hu
    simp only [atRemaining]
    omega
  · split at hu <;> simp at hu
    subst u
    trivial

theorem productivityCell_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n l k : ℕ)
    (T : ProductivityTable Q h) (q : Q) (b : Option (Fin h)) (hl : l+k+1 = n)
    (ht : ∀ u, atRemaining n k u → ∀ c, lookupProductive T k u c = productiveAux A M n k u c) :
    productivityCell A M n l k T q b = productiveAux A M n (k+1) (.mid l q) b := by
  apply Bool.eq_iff_iff.mpr
  rw [productivityCell,productiveAux,decide_eq_true_eq,decide_eq_true_eq]
  apply exists_congr
  intro a
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  simp only [ht u (child_remaining A n l k q a hl u hu)]

theorem productivityRows_correct (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n d : ℕ)
    (hd : d ≤ n) (k : ℕ) (hk : k ≤ d) (u : UState Q) (hu : atRemaining n k u)
    (b : Option (Fin h)) :
    lookupProductive (productivityRows A M n d) k u b = productiveAux A M n k u b := by
  induction d generalizing k u b with
  | zero =>
    have : k = 0 := by omega
    subst k
    cases u <;> rfl
  | succ d ih =>
    cases u with
    | final => cases k <;> rfl
    | mid l q =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [atRemaining] at hu
        by_cases he : k = d
        · subst k
          simp only [lookupProductive,productivityRows,Array.getElem?_push,
            productivityRows_size,ite_true,nextProductRow,Vector.getElem_ofFn]
          let e := Fintype.equivFin (Q × Option (Fin h))
          change productivityCell A M n (n-(d+1)) d (productivityRows A M n d)
            (e.symm (e (q,b))).1 (e.symm (e (q,b))).2 = _
          rw [e.symm_apply_apply]
          rw [show n-(d+1) = l by omega]
          exact productivityCell_eq _ _ _ _ _ _ _ _ (by omega)
            (fun v hv c => ih (by omega) d le_rfl v hv c)
        · rw [← ih (by omega) (k+1) (by omega) (.mid l q) hu b]
          simp only [lookupProductive,productivityRows,Array.getElem?_push,
            productivityRows_size,ite_eq_right he]

theorem productivity_lookup_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n l : ℕ)
    (hl : l < n) (q : Q) (b : Option (Fin h)) :
    lookupProductive (productivityTable A M n) (n-l) (.mid l q) b =
      productiveAux A M n (n-l) (.mid l q) b :=
  productivityRows_correct A M n n le_rfl _ (Nat.sub_le _ _) _ (by
    simp only [atRemaining]; omega) b

def tableEdges [DecidableEq Sym] (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (T : ProductivityTable Q h) (l : ℕ) (q : Q) (b : Option (Fin h)) :
    Finset (Edge Sym Q h) :=
  Finset.univ.biUnion fun a => (Program.succ A n l q a).biUnion fun u =>
    (Finset.univ.filter fun b' =>
      0 < M.psi a b b' ∧ lookupProductive T (n-(l+1)) u (some b') = true).image
      fun b' => (a,u,b')

theorem tableEdges_eq [DecidableEq Sym] (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n l : ℕ)
    (hl : l < n) (q : Q) (b : Option (Fin h)) :
    tableEdges A M n (productivityTable A M n) l q b = edges A M n l q b := by
  unfold tableEdges edges
  apply Finset.biUnion_congr rfl
  intro a _
  apply Finset.biUnion_congr rfl
  intro u hu
  have hc := child_remaining A n l (n-(l+1)) q a (by omega) u hu
  have ht := productivityRows_correct A M n n le_rfl _ (Nat.sub_le _ _) u hc
  simp only [productivityTable,ht]

/-- There are two kinds of hidden labels, the start label and h ordinary
labels. The dense representation stores all h+1 slots even in the layers
that will read only a subset of them. -/
theorem productivity_slots (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) :
    (productivityTable A M n).rows.size * Fintype.card (Q × Option (Fin h)) =
      n * Fintype.card Q * (h+1) := by
  simp [productivityTable,productivityRows_size,Fintype.card_prod,mul_assoc]

omit [Fintype Sym] in
theorem succ_card_le (A : Constraint Sym Q) (n l : ℕ) (q : Q) (a : Sym) :
    (Program.succ A n l q a).card ≤ Fintype.card Q := by
  unfold Program.succ
  split
  · exact Finset.card_image_le.trans (Finset.card_le_univ _)
  · split
    · rw [Finset.card_singleton]
      exact Fintype.card_pos_iff.mpr ⟨A.start⟩
    · simp

/-- Count the entire domain of the existential test in each cell, even
when the first productive child already settles the test. -/
def productivityChecks (A : Constraint Sym Q) (n h : ℕ) :=
  ∑ l ∈ Finset.range n, ∑ q : Q, ∑ _b : Option (Fin h), ∑ a : Sym,
    ∑ _u ∈ Program.succ A n l q a, ∑ _c : Fin h, (1 : ℕ)

theorem productivity_checks (A : Constraint Sym Q) (n h : ℕ) (hh : 0 < h) :
    productivityChecks A n h ≤ 2 * Fintype.card Sym * n * (Fintype.card Q)^2 * h^2 := by
  have hc : productivityChecks A n h ≤
      ∑ _l ∈ Finset.range n, ∑ _q : Q, ∑ _b : Option (Fin h), ∑ _a : Sym,
        Fintype.card Q * h := by
    unfold productivityChecks
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro q _
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro a _
    simpa using Nat.mul_le_mul_right h (succ_card_le A n l q a)
  refine hc.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
    Finset.card_range,smul_eq_mul]
  calc
    _ ≤ n * (Fintype.card Q * (2*h * (Fintype.card Sym * (Fintype.card Q*h)))) := by
      gcongr
      omega
    _ = _ := by ring

/-- The online positivity test needs only the stored Boolean, for every
NFA state. At and beyond the terminal layer both sides are false. -/
theorem lookupProductive_iff_edges [DecidableEq Sym] (A : Constraint Sym Q)
    (M : HMM Sym h) (n l : ℕ) (q : Q) (b : Option (Fin h)) :
    lookupProductive (productivityTable A M.toHMMParams n) (n-l) (.mid l q) b = true ↔
      (edges A M.toHMMParams n l q b).Nonempty := by
  by_cases hl : l < n
  · rw [productivity_lookup_eq A M.toHMMParams n l hl q b,
      productive_iff_mass A M (n-l) l n (by omega) (by omega), edges_iff_mass A M n l hl]
  · simp [show n-l = 0 by omega,lookupProductive,edges,Program.succ,
      show ¬ l+1 < n by omega,show l+1 ≠ n by omega]

/-- The decoder receives the table as an input, shared by all candidates.
Filtering a reached set uses one indexed lookup per state. -/
def tableProductiveSet (T : ProductivityTable Q h) (n l : ℕ)
    (R : Finset Q) (b : Fin h) :=
  R.filter fun q => lookupProductive T (n-l) (.mid l q) (some b) = true

theorem tableProductiveSet_eq [DecidableEq Sym] (A : Constraint Sym Q) (M : HMM Sym h)
    (n l : ℕ) (R : Finset Q) (b : Fin h) :
    tableProductiveSet (productivityTable A M.toHMMParams n) n l R b =
      productiveSet A M n l R b := by
  ext q
  simp only [tableProductiveSet,productiveSet,Finset.mem_filter,lookupProductive_iff_edges]

#print axioms productivity_lookup_eq
#print axioms tableEdges_eq
#print axioms productivity_slots
#print axioms productivity_checks
#print axioms lookupProductive_iff_edges
#print axioms tableProductiveSet_eq

end
end NFALM.Analysis
