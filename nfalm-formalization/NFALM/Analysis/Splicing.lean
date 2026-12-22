import NFALM.Analysis.CompleteAtoms

namespace NFALM.Analysis
open Program Interface
open scoped Classical
noncomputable section
variable {Sym Q : Type} {h : ℕ}

def joinAtom (a z : Atom Sym h) : Atom Sym h := (a.1 ++ z.1, a.2 ++ z.2)

def afterLabel (b : Option (Fin h)) (y : List (Fin h)) : Option (Fin h) :=
  y.foldl (fun _ c => some c) b

theorem join_weight (M : HMMParams ℝ Sym h) (b : Option (Fin h)) (a z : Atom Sym h)
    (he : a.1.length = a.2.length) :
    atomWeight M b (joinAtom a z) =
      atomWeight M b a * atomWeight M (afterLabel b a.2) z := by
  obtain ⟨x,y⟩ := a
  induction x generalizing y b with
  | nil =>
    simp at he
    have := List.length_eq_zero_iff.mp he.symm
    subst y
    simp [atomWeight,joinAtom,HMMParams.pathWeight,afterLabel]
  | cons s x ih =>
    cases y with
    | nil => simp at he
    | cons c y =>
      simp at he
      have ht := ih (some c) y he
      simp only [joinAtom,atomWeight,afterLabel] at ht
      simp only [joinAtom,atomWeight,afterLabel,List.cons_append,List.foldl_cons,
        HMMParams.pathWeight,ht,mul_assoc]

theorem join_inj (F U : Finset (Atom Sym h)) (d : ℕ)
    (hf : ∀ a ∈ F, a.1.length = d ∧ a.2.length = d) :
    Set.InjOn (fun p : Atom Sym h × Atom Sym h => joinAtom p.1 p.2) (F ×ˢ U) := by
  rintro ⟨a,x⟩ ha ⟨b,y⟩ hb hxy
  obtain ⟨ha1,ha2⟩ := hf _ ha.1
  obtain ⟨hb1,hb2⟩ := hf _ hb.1
  change a.1.length = d at ha1
  change a.2.length = d at ha2
  change b.1.length = d at hb1
  change b.2.length = d at hb2
  have ex := congrArg Prod.fst hxy
  have ey := congrArg Prod.snd hxy
  change a.1 ++ x.1 = b.1 ++ y.1 at ex
  change a.2 ++ x.2 = b.2 ++ y.2 at ey
  have e1 := List.append_inj ex (ha1.trans hb1.symm)
  have e2 := List.append_inj ey (ha2.trans hb2.symm)
  exact Prod.ext (Prod.ext e1.1 e2.1) (Prod.ext e1.2 e2.2)

variable [Fintype Sym] [DecidableEq Sym] [LinearOrder Q]

omit [Fintype Sym] [DecidableEq Sym] in
theorem splice_accept (A : Constraint Sym Q) (R : Finset Q) (q : Q) (x y : List Sym)
    (hq : q ∈ A.evalFrom R x) (ha : (A.evalFrom {q} y ∩ A.accept).Nonempty) :
    (A.evalFrom R (x ++ y) ∩ A.accept).Nonempty := by
  have he : A.evalFrom R (x ++ y) = A.evalFrom (A.evalFrom R x) y := by
    simp [Constraint.evalFrom]
  rw [he,cacheRow_correct]
  simp [cacheRow_correct] at ha
  exact ⟨q,hq,ha⟩

/-- Every prefix reaching the same state and label can be joined to
every accepted continuation there. Equal length gives injectivity. -/
theorem splice_bound (A : Constraint Sym Q) (M : HMM Sym h) (R : Finset Q) (q : Q)
    (b c : Option (Fin h)) (d k : ℕ) (F : Finset (Atom Sym h))
    (hf : ∀ a ∈ F, a.1.length = d ∧ a.2.length = d ∧
      q ∈ A.evalFrom R a.1 ∧ afterLabel b a.2 = c ∧ 0 < atomWeight M.toHMMParams b a) :
    (∑ a ∈ F, atomWeight M.toHMMParams b a) * suffixMass A M k {q} c ≤
      suffixMass A M (d+k) R b := by
  let U := words A M k {q} c
  let f := fun p : Atom Sym h × Atom Sym h => joinAtom p.1 p.2
  have hi := join_inj F U d (fun a ha => ⟨(hf a ha).1,(hf a ha).2.1⟩)
  have hinj : Set.InjOn f ↑(F ×ˢ U) := by simpa only [Finset.coe_product,f] using hi
  have hw (a) (ha : a ∈ F) (z) : atomWeight M.toHMMParams b (joinAtom a z) =
      atomWeight M.toHMMParams b a * atomWeight M.toHMMParams c z := by
    obtain ⟨hx,hy,_,hc,_⟩ := hf a ha
    rw [join_weight _ _ _ _ (hx.trans hy.symm),hc]
  have hs : (F ×ˢ U).image f ⊆ words A M (d+k) R b := by
    intro t ht
    obtain ⟨⟨a,z⟩,haz,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,hz⟩ := Finset.mem_product.mp haz
    obtain ⟨hx,hy,hq,_,hpa⟩ := hf a ha
    obtain ⟨hx',hy',hacc,hpz⟩ := (words_mem A M k {q} c z).mp hz
    apply (words_mem A M (d+k) R b _).mpr
    refine ⟨?_,?_,splice_accept A R q a.1 z.1 hq hacc,?_⟩
    · simpa [f,joinAtom] using congrArg₂ (· + ·) hx hx'
    · simpa [f,joinAtom] using congrArg₂ (· + ·) hy hy'
    · exact (hw a ha z).symm ▸ mul_pos hpa hpz
  rw [← words_mass A M (d+k) R b]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun z _ _ => pathWeight_nonneg M b z.1 z.2))
  rw [Finset.sum_image hinj, Finset.sum_product, ← words_mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => (hw a ha z).symm

def before (d : ℕ) (z : Atom Sym h) : Atom Sym h := (z.1.take d,z.2.take d)
def remaining (d : ℕ) (z : Atom Sym h) : Atom Sym h := (z.1.drop d,z.2.drop d)

omit [Fintype Sym] [DecidableEq Sym] in
theorem split_atom (d : ℕ) (z : Atom Sym h) : joinAtom (before d z) (remaining d z) = z := by
  simp [joinAtom,before,remaining]

theorem shared_suffix (A : Constraint Sym Q) (M : HMM Sym h) (R : Finset Q) (q : Q)
    (b c : Option (Fin h)) (d k : ℕ) (F : Finset (Atom Sym h)) (z : Atom Sym h)
    (hz : 0 < atomWeight M.toHMMParams c z)
    (hf : ∀ a ∈ F, a ∈ words A M (d+k) R b ∧ remaining d a = z ∧
      q ∈ A.evalFrom R (before d a).1 ∧ afterLabel b (before d a).2 = c) :
    (∑ a ∈ F, atomWeight M.toHMMParams b a) *
      suffixMass A M k {q} c ≤ suffixMass A M (d+k) R b * atomWeight M.toHMMParams c z := by
  have hi : Set.InjOn (before (Sym := Sym) (h := h) d) F := by
    intro x hx y hy he
    have he' := (hf x hx).2.1.trans (hf y hy).2.1.symm
    exact (split_atom d x).symm.trans ((congrArg₂ joinAtom he he').trans (split_atom d y))
  have hlen (a) (ha : a ∈ F) : (before d a).1.length = d ∧ (before d a).2.length = d := by
    obtain ⟨hx,hy,_⟩ := (words_mem A M _ _ _ a).mp (hf a ha).1
    simp [before,hx,hy]
  have he (a) (ha : a ∈ F) : atomWeight M.toHMMParams b a =
      atomWeight M.toHMMParams b (before d a) * atomWeight M.toHMMParams c z := by
    have hd := hlen a ha
    have hw := join_weight M.toHMMParams b (before d a) (remaining d a) (hd.1.trans hd.2.symm)
    rw [split_atom,(hf a ha).2.1,(hf a ha).2.2.2] at hw
    exact hw
  have hbound := splice_bound A M R q b c d k (F.image (before d)) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hm,_,hq,hc⟩ := hf a ha
    have hw := ((words_mem A M _ _ _ a).mp hm).2.2.2
    rw [he a ha] at hw
    exact ⟨(hlen a ha).1,(hlen a ha).2,hq,hc,pos_of_mul_pos_left hw hz.le⟩)
  rw [Finset.sum_image hi] at hbound
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hbound hz.le

theorem collision_cost (A : Constraint Sym Q) (M : HMM Sym h) (R : Finset Q) (q : Q)
    (b c : Option (Fin h)) (d k : ℕ) (F : Finset (Atom Sym h)) (z : Atom Sym h)
    (hz : 0 < atomWeight M.toHMMParams c z)
    (hf : ∀ a ∈ F, a ∈ words A M (d+k) R b ∧ remaining d a = z ∧
      q ∈ A.evalFrom R (before d a).1 ∧ afterLabel b (before d a).2 = c)
    (κ : ℝ) (hk : κ < 1) :
    (∑ a ∈ F, atomWeight M.toHMMParams b a) *
      (suffixMass A M k {q} c / ((1-κ) * atomWeight M.toHMMParams c z)) ≤
        suffixMass A M (d+k) R b / (1-κ) := by
  have h1 := sub_pos.mpr hk
  rw [← mul_div_assoc,mul_comm (1-κ), div_mul_eq_div_div, div_le_div_iff_of_pos_right h1]
  exact (div_le_iff₀ hz).mpr (shared_suffix A M R q b c d k F z hz hf)

#print axioms collision_cost
end
end NFALM.Analysis
