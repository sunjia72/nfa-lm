import NFALM.Analysis.Mixed

namespace NFALM.Analysis
open scoped ENNReal Classical
noncomputable section
variable {α ι β Ω : Type}

/-- The linear term records the variance allowance already charged to
each original sample. Its coefficient increases on traversing a node. -/
def potential (S : Finset α) (w a : α → ℝ) (c : ℝ) (v : α → ℝ) :=
  ((∑ z ∈ S, w z * v z) - c)^2 + ∑ z ∈ S, a z * w z * v z

def pushWeight (S : Finset α) (j : α → ι) (w : α → ℝ) (i : ι) :=
  ∑ z ∈ S with j z = i, w z

theorem push_sum (S : Finset α) (j : α → ι) (w : α → ℝ) (x : ι → ℝ) :
    ∑ i ∈ S.image j, pushWeight S j w i * x i = ∑ z ∈ S, w z * x (j z) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to
    (fun z hz => Finset.mem_image_of_mem j hz) (fun z => w z * x (j z)))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pushWeight,Finset.sum_mul]
  exact Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]

def shifted (S : Finset α) (p : α → Prop) (w v : α → ℝ) (c : ℝ) :=
  c - ∑ z ∈ S with ¬ p z, w z * v z

def allowance (S : Finset α) (p : α → Prop) (j : α → ι) (w a v : α → ℝ) (x : ι → ℝ) :=
  (∑ z ∈ S with p z, a z * w z * x (j z)) + ∑ z ∈ S with ¬ p z, a z * w z * v z

theorem allowance_affine (S : Finset α) (p : α → Prop) (j : α → ι) (w a v : α → ℝ) :
    AffineTest ((S.filter p).image j) (allowance S p j w a v) := by
  exact (AffineTest.sum (S.filter p) (fun z x => a z * w z * x (j z))
    (fun z hz => (AffineTest.coord _ _ (Finset.mem_image_of_mem j hz)).scale _)).add (.const _ _)

theorem potential_split (S : Finset α) (p : α → Prop) (j : α → ι) (w a v : α → ℝ)
    (c : ℝ) (x : ι → ℝ) (y : α → ℝ)
    (hy : ∀ z ∈ S, y z = if p z then x (j z) else v z) :
    potential S w a c y =
      ((∑ i ∈ (S.filter p).image j, pushWeight (S.filter p) j w i * x i) -
        shifted S p w v c)^2 + allowance S p j w a v x := by
  have he (f : α → ℝ) : ∑ z ∈ S, f z * y z =
      (∑ z ∈ S with p z, f z * x (j z)) + ∑ z ∈ S with ¬ p z, f z * v z := by
    rw [← Finset.sum_filter_add_sum_filter_not S p]
    congr 1
    · refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hz
      rw [hy z hs,ite_eq_left hp]
    · refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hz
      rw [hy z hs,ite_eq_right hp]
  rw [potential,he w,he (fun z => a z * w z),push_sum,shifted,allowance]
  ring

theorem correction_le (T : Finset α) (j : α → ι) (w : α → ℝ) (μ C : ι → ℝ) (D : ℝ)
    (hw : ∀ z ∈ T, 0 ≤ w z) (hm : ∀ i ∈ T.image j, 0 ≤ μ i)
    (hcost : ∀ i ∈ T.image j, pushWeight T j w i * C i ≤ D) :
    ∑ i ∈ T.image j, (pushWeight T j w i)^2 * μ i * (C i - μ i) ≤
      ∑ z ∈ T, D * w z * μ (j z) := by
  simp_rw [mul_assoc D]
  rw [← Finset.mul_sum, ← push_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw' : 0 ≤ pushWeight T j w i :=
    Finset.sum_nonneg fun z hz => hw z (Finset.mem_filter.mp hz).1
  have hl := hm i hi
  calc
    _ = (pushWeight T j w i * (C i - μ i)) * (pushWeight T j w i * μ i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (sub_le_self _ hl) hw').trans (hcost i hi)) (mul_nonneg hw' hl)

theorem potential_charge (S : Finset α) (p : α → Prop) (j : α → ι) (w a v : α → ℝ)
    (c : ℝ) (μ C : ι → ℝ) (D : ℝ)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hm : ∀ i ∈ (S.filter p).image j, 0 ≤ μ i)
    (hcost : ∀ i ∈ (S.filter p).image j, pushWeight (S.filter p) j w i * C i ≤ D)
    (y a' : α → ℝ) (hy : ∀ z ∈ S, y z = if p z then μ (j z) else v z)
    (ha : ∀ z ∈ S, a' z = if p z then a z + D else a z) :
    quadraticBound ((S.filter p).image j) (pushWeight (S.filter p) j w) C (shifted S p w v c) μ +
      allowance S p j w a v μ ≤ potential S w a' c y := by
  rw [potential_split S p j w a' v c μ y hy,quadraticBound,add_assoc]
  apply add_le_add_right
  rw [allowance,allowance,← add_assoc]
  apply add_le_add
  · refine le_trans (add_le_add_left (correction_le _ j w μ C D
      (fun z hz => hw z (Finset.mem_filter.mp hz).1) hm hcost) _) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hz
    rw [ha z hs,ite_eq_left hp]
    exact le_of_eq (by ring)
  · refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hz
    rw [ha z hs,ite_eq_right hp]

theorem allowance_nonneg (S : Finset α) (p : α → Prop) (j : α → ι) (w a v : α → ℝ)
    (x : ι → ℝ) (hw : ∀ z ∈ S, 0 ≤ w z) (ha : ∀ z ∈ S, 0 ≤ a z)
    (hv : ∀ z ∈ S, 0 ≤ v z) (hx : ∀ i ∈ (S.filter p).image j, 0 ≤ x i) :
    0 ≤ allowance S p j w a v x := by
  refine add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_)
  · intro z hz
    have hs := (Finset.mem_filter.mp hz).1
    exact mul_nonneg (mul_nonneg (ha z hs) (hw z hs)) (hx _ (Finset.mem_image_of_mem j hz))
  · intro z hz
    have hs := (Finset.mem_filter.mp hz).1
    exact mul_nonneg (mul_nonneg (ha z hs) (hw z hs)) (hv z hs)

theorem potential_step (P : PMF Ω) (hp : P.support.Finite)
    (B : Finset β) (S : β → Finset α) (p : α → Prop) (j : α → ι)
    (w a a' v y : α → ℝ) (c D : ℝ) (Y : Ω → α → ℝ) (X : Ω → ι → ℝ) (μ C : ι → ℝ)
    (hw : ∀ b ∈ B, ∀ z ∈ S b, 0 ≤ w z) (ha : ∀ b ∈ B, ∀ z ∈ S b, 0 ≤ a z)
    (hv : ∀ z, 0 ≤ v z)
    (hy : ∀ b ∈ B, ∀ z ∈ S b, y z = if p z then μ (j z) else v z)
    (hY : ∀ t ∈ P.support, ∀ b ∈ B, ∀ z ∈ S b, Y t z = if p z then X t (j z) else v z)
    (ha' : ∀ b ∈ B, ∀ z ∈ S b, a' z = if p z then a z + D else a z)
    (hd : ∀ b ∈ B, ∀ d ∈ B, b ≠ d → Disjoint (((S b).filter p).image j) (((S d).filter p).image j))
    (hcost : ∀ b ∈ B, ∀ i ∈ ((S b).filter p).image j, pushWeight ((S b).filter p) j w i * C i ≤ D)
    (hx : ∀ t ∈ P.support, ∀ i ∈ B.biUnion (fun b => ((S b).filter p).image j), 0 ≤ X t i ∧ X t i ≤ C i)
    (hm : ∀ i ∈ B.biUnion (fun b => ((S b).filter p).image j), 0 ≤ μ i ∧ μ i ≤ C i)
    (h : ∀ F ⊆ B.biUnion (fun b => ((S b).filter p).image j),
      ex P (fun t => ∏ i ∈ F, ENNReal.ofReal (X t i)) = ∏ i ∈ F, ENNReal.ofReal (μ i)) :
    ex P (fun t => ENNReal.ofReal (∏ b ∈ B, potential (S b) w a c (Y t))) ≤
      ENNReal.ofReal (∏ b ∈ B, potential (S b) w a' c y) := by
  let J := fun b => ((S b).filter p).image j
  have hs (b) (hb : b ∈ B) : J b ⊆ B.biUnion J :=
    fun _ hi => Finset.mem_biUnion.mpr ⟨b,hb,hi⟩
  have hq := mixed_step P hp B J X μ C (fun b => pushWeight ((S b).filter p) j w)
    (fun b => shifted (S b) p w v c) (fun b => allowance (S b) p j w a v) hd
    (fun _ _ => allowance_affine _ _ _ _ _ _)
    (fun t ht b hb => allowance_nonneg _ _ _ _ _ _ _ (hw b hb) (ha b hb) (fun z _ => hv z)
      (fun _ hi => (hx t ht _ (hs b hb hi)).1)) hx (fun i hi => (hm i hi).1) h
  refine le_trans (ex_support_congr _ ?_).le (hq.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro t ht
    exact congrArg ENNReal.ofReal (Finset.prod_congr rfl fun b hb =>
      potential_split (S b) p j w a v c (X t) (Y t) (hY t ht b hb))
  · apply Finset.prod_le_prod₀
    · intro b hb
      apply add_nonneg _ (allowance_nonneg _ _ _ _ _ _ _ (hw b hb) (ha b hb)
        (fun z _ => hv z) (fun _ hi => (hm _ (hs b hb hi)).1))
      refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg ?_)
      intro i hi
      obtain ⟨h0,h1⟩ := hm i (hs b hb hi)
      exact mul_nonneg (mul_nonneg (sq_nonneg _) h0) (sub_nonneg.mpr h1)
    · exact fun b hb => potential_charge (S b) p j w a v c μ C D (hw b hb)
        (fun _ hi => (hm _ (hs b hb hi)).1) (hcost b hb) y a' (hy b hb) (ha' b hb)

#print axioms potential_step
end
end NFALM.Analysis
