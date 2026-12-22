import NFALM.Analysis.Incremental
import NFALM.Analysis.OnlineCost

/-!
Tagged scans can emit one entry for every input occurrence. After the
canonical test, dropping tags never identifies distinct survivors. Thus
a scan can append accepted records directly, without comparing suffixes
for equality or keeping a hash table of words.
-/
namespace NFALM.Analysis
open Program
open scoped Classical
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

/-- The expansion input has one distinct entry per child atom and edge. -/
theorem preCandidates_card [Fintype Sym] (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h)) (r : ℕ) :
    (preCandidates A M n s l q b r).card =
      ∑ e ∈ edges A M n l q b, ((s.node e.2.1 (some e.2.2)).S r).card := by
  unfold preCandidates candidates
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro e _
    apply Finset.card_image_iff.mpr
    intro x _ y _ he
    exact (Prod.mk.inj (tagged_injective he)).2
  · intro e _ f _ hne
    apply Finset.disjoint_left.mpr
    intro z hx hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hy
    exact hne (Prod.mk.inj (tagged_injective he)).1.symm

/-- The online input also counts every occurrence before thinning. -/
theorem queryCandidates_card (s : Rep Q ℝ Sym h) (l : ℕ) (b : Fin h) (B : Finset Q) (r : ℕ) :
    (queryCandidates s l b B r).card =
      ∑ q ∈ B, ((s.node (.mid l q) (some b)).S r).card := by
  unfold queryCandidates
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro q _
    apply Finset.card_image_iff.mpr
    intro x _ y _ he
    exact (Prod.mk.inj he).2
  · intro q _ t _ hne
    apply Finset.disjoint_left.mpr
    intro z hx hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hy
    exact hne (Prod.mk.inj he).1.symm

/-- In precomputation the prepended token and hidden label determine two
parts of the edge. The successful canonical test fixes its child state. -/
theorem cachedExpand_survivors [Fintype Sym] (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (s : Rep Q ℝ Sym h) (l : ℕ) (q : Q) (b : Option (Fin h)) (r : ℕ)
    (kept : Finset (Branch Sym Q h)) (hk : kept ⊆ preCandidates A M n s l q b r) :
    let survivors := kept.filter fun z =>
      cacheSuccessor A n l q z.1.1 z.2.1.tail = some z.1.2.1
    (survivors.image Prod.snd).card = survivors.card := by
  intro survivors
  apply Finset.card_image_iff.mpr
  intro i hi j hj he
  obtain ⟨hi,hci⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hcj⟩ := Finset.mem_filter.mp hj
  obtain ⟨⟨a,u,c⟩,_,ht⟩ := Finset.mem_biUnion.mp (hk hi)
  obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨⟨d,v,e⟩,_,ht⟩ := Finset.mem_biUnion.mp (hk hj)
  obtain ⟨⟨w,z⟩,_,rfl⟩ := Finset.mem_image.mp ht
  simp only [tagged,prependAtom,Prod.mk.injEq,List.cons.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
  have huv : u = v := Option.some.inj (hci.symm.trans hcj)
  subst v
  rfl

/-- Applies to the online cache choice of cachedCell, and to any other
deterministic selector that depends only on the token suffix. -/
theorem cachedCell_survivors (pick : List Sym → Option Q) (kept : Finset (Q × Atom Sym h)) :
    let survivors := kept.filter fun z => pick z.2.1 = some z.1
    (survivors.image Prod.snd).card = survivors.card := by
  intro survivors
  apply Finset.card_image_iff.mpr
  rintro ⟨q,x⟩ hx ⟨t,y⟩ hy he
  change x = y at he
  subst y
  have hq : pick x.1 = some q := (Finset.mem_filter.mp hx).2
  have ht : pick x.1 = some t := (Finset.mem_filter.mp hy).2
  exact Prod.ext (Option.some.inj (hq.symm.trans ht)) rfl

#print axioms preCandidates_card
#print axioms queryCandidates_card
#print axioms cachedExpand_survivors
#print axioms cachedCell_survivors
end NFALM.Analysis
