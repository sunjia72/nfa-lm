import NFALM.Analysis.Potential
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section
variable {α ι Ω : Type}

abbrev Row (par : Params ℝ) := Fin (par.ns * par.nt)

def rows (par : Params ℝ) (b : Fin par.nt) :=
  Finset.univ.filter fun r : Row par => r.val ∈ Finset.Ico (par.ns*b.val) (par.ns*(b.val+1))

theorem rows_image (par : Params ℝ) (b : Fin par.nt) :
    (rows par b).image Fin.val = Finset.Ico (par.ns*b.val) (par.ns*(b.val+1)) := by
  ext r
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hx).2
  · intro h
    have hr := (Finset.mem_Ico.mp h).2.trans_le (Nat.mul_le_mul_left par.ns b.isLt)
    exact Finset.mem_image.mpr ⟨⟨r,hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem rows_card (par : Params ℝ) (b : Fin par.nt) : (rows par b).card = par.ns := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,rows_image,Nat.card_Ico,Nat.mul_add]
  simp

theorem row_lt (par : Params ℝ) (b d : Fin par.nt) (h : b < d)
    (r t : Row par) (hr : r ∈ rows par b) (ht : t ∈ rows par d) : r < t :=
  ((Finset.mem_Ico.mp (Finset.mem_filter.mp hr).2).2.trans_le
    (Nat.mul_le_mul_left par.ns h)).trans_le (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).2).1

def liftIndex (j : α → ι) {par : Params ℝ} (a : Row par × α) : Row par × ι := (a.1,j a.2)

local instance (priority := high) pairDecidable (m : ℕ) (α : Type) : DecidableEq (Fin m × α) :=
  fun a b => Classical.propDecidable (a = b)

theorem slot_disjoint (par : Params ℝ) (U : Finset α) (p : α → Prop) (j : α → ι)
    (b d : Fin par.nt) (hne : b ≠ d) :
    Disjoint ((((rows par b) ×ˢ U).filter fun a => p a.2).image (liftIndex j (par := par)))
      ((((rows par d) ×ˢ U).filter fun a => p a.2).image (liftIndex j (par := par))) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hi'
  have h : y.1 = x.1 := congrArg (fun a : Row par × ι => a.1) he
  have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact (row_lt par b d hlt _ _ h1 h2).ne h.symm
  · exact (row_lt par d b hlt _ _ h2 h1).ne h

theorem slot_weight (par : Params ℝ) (U : Finset α) (p : α → Prop)
    (j : α → ι) (b : Fin par.nt) (w : α → ℝ)
    (i : Row par × ι) (hi : i.1 ∈ rows par b) :
    pushWeight (((rows par b) ×ˢ U).filter fun a => p a.2) (liftIndex j (par := par))
      (fun a => w a.2) i = pushWeight (U.filter p) j w i.2 := by
  unfold pushWeight
  symm
  refine Finset.sum_bij (fun a _ => (i.1,a)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h,hj⟩ := Finset.mem_filter.mp ha
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp h
    apply (@Finset.mem_filter _ (fun a => liftIndex j (par := par) a = i) (fun _ => Classical.propDecidable _) _ _).mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hu⟩,hp⟩,Prod.ext rfl hj⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · rintro ⟨r,a⟩ ha
    simp [liftIndex,Prod.ext_iff] at ha
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha.1.1.2,ha.1.2⟩,ha.2.2⟩,
      Prod.ext ha.2.1.symm rfl⟩
  · exact fun _ _ => rfl

def blockProduct (par : Params ℝ) (B : Finset (Fin par.nt)) (U : Finset α)
    (w a : α → ℝ) (W : ℝ) (v : Row par × α → ℝ) :=
  ENNReal.ofReal (∏ b ∈ B, potential (rows par b ×ˢ U) (fun z => w z.2) (fun z => a z.2)
    (par.ns * W) v)

theorem block_step [DecidableEq ι] (P : PMF Ω) (hp : P.support.Finite)
    (par : Params ℝ) (B : Finset (Fin par.nt)) (U : Finset α)
    (p : α → Prop) (j : α → ι) (w a a' : α → ℝ) (W D : ℝ)
    (v y : Row par × α → ℝ) (Y : Ω → Row par × α → ℝ)
    (X : Ω → Row par × ι → ℝ) (μ : Row par × ι → ℝ) (C : ι → ℝ)
    (hw : ∀ z ∈ U, 0 ≤ w z) (ha : ∀ z ∈ U, 0 ≤ a z) (hv : ∀ z, 0 ≤ v z)
    (hy : ∀ r z, z ∈ U → y (r,z) = if p z then μ (r,j z) else v (r,z))
    (hY : ∀ t ∈ P.support, ∀ r z, z ∈ U → Y t (r,z) = if p z then X t (r,j z) else v (r,z))
    (ha' : ∀ z ∈ U, a' z = if p z then a z + D else a z)
    (hcost : ∀ i ∈ (U.filter p).image j, pushWeight (U.filter p) j w i * C i ≤ D)
    (hx : ∀ t ∈ P.support, ∀ r i, i ∈ (U.filter p).image j → 0 ≤ X t (r,i) ∧ X t (r,i) ≤ C i)
    (hm : ∀ i, 0 ≤ μ i)
    (h : ∀ F : Finset (Row par × ι), (∀ i ∈ F, i.2 ∈ (U.filter p).image j) →
      ex P (fun t => ∏ i ∈ F, ENNReal.ofReal (X t i)) = ∏ i ∈ F, ENNReal.ofReal (μ i)) :
    ex P (fun t => blockProduct par B U w a W (Y t)) ≤ blockProduct par B U w a' W y := by
  let J := fun b => (((rows par b ×ˢ U).filter fun z => p z.2).image (liftIndex j (par := par)))
  have hi (b) (i) (hi : i ∈ J b) : i.1 ∈ rows par b ∧ i.2 ∈ (U.filter p).image j := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨hr,hu⟩ := Finset.mem_product.mp h
    exact ⟨hr,Finset.mem_image_of_mem j (Finset.mem_filter.mpr ⟨hu,hp⟩)⟩
  have hall (i) (hi' : i ∈ B.biUnion J) : i.2 ∈ (U.filter p).image j := by
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hi'
    exact (hi b i hb).2
  apply potential_step P hp B (fun b => rows par b ×ˢ U) (fun z => p z.2)
    (liftIndex j (par := par)) (fun z => w z.2) (fun z => a z.2) (fun z => a' z.2)
    v y (par.ns * W) D Y X μ (fun i => C i.2)
  · exact fun _ _ z hz => hw z.2 (Finset.mem_product.mp hz).2
  · exact fun _ _ z hz => ha z.2 (Finset.mem_product.mp hz).2
  · exact hv
  · exact fun _ _ z hz => hy _ _ (Finset.mem_product.mp hz).2
  · exact fun t ht _ _ z hz => hY t ht _ _ (Finset.mem_product.mp hz).2
  · exact fun _ _ z hz => ha' _ (Finset.mem_product.mp hz).2
  · exact fun b _ d _ => slot_disjoint par U p j b d
  · intro b _ i hI
    obtain ⟨hr,hj⟩ := hi b i hI
    rw [slot_weight par U p j b w i hr]
    exact hcost _ hj
  · exact fun t ht i hI => hx t ht _ _ (hall i hI)
  · intro i hI
    have hj := hall i hI
    have h1 := h {i} (by simpa using hj)
    simp only [Finset.prod_singleton] at h1
    have hu : ENNReal.ofReal (μ i) ≤ ENNReal.ofReal (C i.2) := by
      rw [← h1, ← ex_constant P (ENNReal.ofReal (C i.2))]
      exact ex_le_support P fun t ht => ENNReal.ofReal_le_ofReal (hx t ht _ _ hj).2
    obtain ⟨t,ht⟩ := P.support_nonempty
    have hc := (hx t ht i.1 i.2 hj).1.trans (hx t ht i.1 i.2 hj).2
    exact ⟨hm i,(ENNReal.ofReal_le_ofReal_iff hc).mp hu⟩
  · exact fun F hs => h F (fun i hI => hall i (hs hI))

#print axioms block_step
end
end NFALM.Analysis
