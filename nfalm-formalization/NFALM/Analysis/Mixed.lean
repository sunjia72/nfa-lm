import NFALM.Analysis.RowBound
import NFALM.Analysis.FiniteLaw
namespace NFALM.Analysis
open scoped ENNReal Classical
noncomputable section
variable {Ω ι β : Type}

/-- A test built from constants and coordinates, with products only on
disjoint sets of coordinates. No independence assumption on the law. -/
inductive AffineTest : Finset ι → ((ι → ℝ) → ℝ) → Prop
  | const (I : Finset ι) (a : ℝ) : AffineTest I (fun _ => a)
  | coord (I : Finset ι) (i : ι) (hi : i ∈ I) : AffineTest I (fun x => x i)
  | add {I f g} (hf : AffineTest I f) (hg : AffineTest I g) : AffineTest I (fun x => f x + g x)
  | mul {I J f g} (hd : Disjoint I J) (hf : AffineTest I f) (hg : AffineTest J g) :
      AffineTest (I ∪ J) (fun x => f x * g x)
  | mono {I J f} (h : I ⊆ J) (hf : AffineTest I f) : AffineTest J f

variable {I : Finset ι} {f : (ι → ℝ) → ℝ}

theorem AffineTest.avg_mul (hf : AffineTest I f) (P : PMF Ω) (hp : P.support.Finite)
    (X : Ω → ι → ℝ) (μ : ι → ℝ) (g : Ω → ℝ) (v : ℝ)
    (h : ∀ F ⊆ I, avg P hp (fun t => g t * ∏ i ∈ F, X t i) = v * ∏ i ∈ F, μ i) :
    avg P hp (fun t => g t * f (X t)) = v * f μ := by
  induction hf generalizing g v with
  | const I a =>
    have he := h ∅ (Finset.empty_subset _)
    simp only [Finset.prod_empty,mul_one] at he
    rw [← he]
    change (∑ t ∈ hp.toFinset, (P t).toReal * (g t * a)) =
      (∑ t ∈ hp.toFinset, (P t).toReal * g t) * a
    simp [Finset.sum_mul,mul_assoc]
  | coord I i hi => simpa using h {i} (Finset.singleton_subset_iff.mpr hi)
  | add hf hg ih ig =>
    simp only [mul_add]
    exact (map_add (avg P hp) (fun t => g t * _ ) (fun t => g t * _)).trans
      (congrArg₂ (· + ·) (ih g v h) (ig g v h))
  | mono hs hf ih => exact ih g v fun F hF => h F (hF.trans hs)
  | @mul I J f k hd hf hk ih ik =>
    simp only [← mul_assoc]
    apply ik
    intro F hF
    have he := ih (fun t => g t * ∏ i ∈ F, X t i) (v * ∏ i ∈ F, μ i) (by
      intro S hS
      have hd' := Disjoint.mono hF hS hd.symm
      simp only [mul_assoc,← Finset.prod_union hd']
      exact h _ (Finset.union_subset (hF.trans Finset.subset_union_right)
        (hS.trans Finset.subset_union_left)))
    simpa only [mul_right_comm _ (f _)] using he

theorem AffineTest.average (hf : AffineTest I f) (P : PMF Ω) (hp : P.support.Finite)
    (X : Ω → ι → ℝ) (μ : ι → ℝ)
    (h : ∀ F ⊆ I, avg P hp (fun t => ∏ i ∈ F, X t i) = ∏ i ∈ F, μ i) :
    avg P hp (fun t => f (X t)) = f μ := by
  simpa using hf.avg_mul P hp X μ (fun _ => 1) 1 (by simpa using h)

theorem AffineTest.scale (hf : AffineTest I f) (a : ℝ) :
    AffineTest I (fun x => a * f x) := by
  simpa using AffineTest.mul (Finset.disjoint_empty_left I) (AffineTest.const ∅ a) hf

theorem AffineTest.sum (B : Finset β) (g : β → (ι → ℝ) → ℝ)
    (hg : ∀ b ∈ B, AffineTest I (g b)) : AffineTest I (fun x => ∑ b ∈ B, g b x) := by
  induction B using Finset.induction_on with
  | empty => simpa using (AffineTest.const I 0)
  | @insert b B hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hg b (by simp)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem AffineTest.prod (B : Finset β) (J : β → Finset ι) (g : β → (ι → ℝ) → ℝ)
    (hd : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint (J b) (J c))
    (hg : ∀ b ∈ B, AffineTest (J b) (g b)) :
    AffineTest (B.biUnion J) (fun x => ∏ b ∈ B, g b x) := by
  induction B using Finset.induction_on with
  | empty => simp; exact .const _ _
  | @insert b B hb ih =>
    simp only [Finset.prod_insert hb,Finset.biUnion_insert]
    simp only [Finset.forall_mem_insert] at hd hg
    apply AffineTest.mul _ hg.1 (ih (fun c hc => (hd.2 c hc).2) hg.2)
    rw [Finset.disjoint_left]
    intro i hi hm
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hm
    exact Finset.disjoint_left.mp (hd.1.2 j hj (by rintro rfl; contradiction)) hi hij

def quadraticBound (I : Finset ι) (w C : ι → ℝ) (c : ℝ) (x : ι → ℝ) :=
  ((∑ i ∈ I, w i * x i) - c)^2 + ∑ i ∈ I, (w i)^2 * x i * (C i - x i)

theorem quadratic_affine (I : Finset ι) (w C : ι → ℝ) (c : ℝ) :
    AffineTest I (quadraticBound I w C c) := by
  induction I using Finset.induction_on with
  | empty =>
    simp [show quadraticBound (∅ : Finset ι) w C c = fun _ => c^2 from by
      funext x; simp [quadraticBound]]
    exact .const _ _
  | @insert i I hi ih =>
    have he : quadraticBound (insert i I) w C c = fun x =>
        quadraticBound I w C c x +
        x i * ((2 * w i) * (∑ j ∈ I, w j * x j) + ((w i)^2 * C i - 2 * c * w i)) := by
      funext x
      simp only [quadraticBound,Finset.sum_insert hi]
      ring
    rw [he]
    apply AffineTest.add (ih.mono (Finset.subset_insert _ _))
    have hs := AffineTest.sum (I := I) I (fun j x => w j * x j)
      (fun j hj => (AffineTest.coord I j hj).scale (w j))
    simpa only [Finset.singleton_union] using
      AffineTest.mul (Finset.disjoint_singleton_left.mpr hi)
        (AffineTest.coord {i} i (by simp)) ((hs.scale (2 * w i)).add
          (.const I ((w i)^2 * C i - 2 * c * w i)))

theorem avg_of_products (P : PMF Ω) (hp : P.support.Finite)
    (X : Ω → ι → ℝ) (μ : ι → ℝ) (hx : ∀ t ∈ P.support, ∀ i ∈ I, 0 ≤ X t i)
    (h : ∀ F ⊆ I, ex P (fun t => ∏ i ∈ F, ENNReal.ofReal (X t i)) =
      ∏ i ∈ F, ENNReal.ofReal (μ i)) (hm : ∀ i ∈ I, 0 ≤ μ i)
    (F : Finset ι) (hs : F ⊆ I) :
    avg P hp (fun t => ∏ i ∈ F, X t i) = ∏ i ∈ F, μ i := by
  have h0 (t) (ht : t ∈ P.support) : 0 ≤ ∏ i ∈ F, X t i :=
    Finset.prod_nonneg fun i hi => hx t ht i (hs hi)
  have h1 : 0 ≤ avg P hp (fun t => ∏ i ∈ F, X t i) :=
    Finset.sum_nonneg fun t ht => mul_nonneg ENNReal.toReal_nonneg (h0 t (hp.mem_toFinset.mp ht))
  apply (ENNReal.ofReal_eq_ofReal_iff h1 (Finset.prod_nonneg fun i hi => hm i (hs hi))).mp
  rw [← ex_avg P hp _ h0, ENNReal.ofReal_prod_of_nonneg (fun i hi => hm i (hs hi))]
  refine Eq.trans (ex_support_congr _ ?_) (h F hs)
  exact fun t ht => ENNReal.ofReal_prod_of_nonneg fun i hi => hx t ht i (hs hi)

/-- A simultaneous conditional bound. The extra affine term carries
variance already accumulated in earlier steps of the backwards proof. -/
theorem mixed_step (P : PMF Ω) (hp : P.support.Finite) (B : Finset β)
    (J : β → Finset ι) (X : Ω → ι → ℝ) (μ C : ι → ℝ) (w : β → ι → ℝ)
    (c : β → ℝ) (L : β → (ι → ℝ) → ℝ)
    (hd : ∀ b ∈ B, ∀ d ∈ B, b ≠ d → Disjoint (J b) (J d))
    (ha : ∀ b ∈ B, AffineTest (J b) (L b))
    (hl : ∀ t ∈ P.support, ∀ b ∈ B, 0 ≤ L b (X t))
    (hx : ∀ t ∈ P.support, ∀ i ∈ B.biUnion J, 0 ≤ X t i ∧ X t i ≤ C i)
    (hm : ∀ i ∈ B.biUnion J, 0 ≤ μ i)
    (h : ∀ F ⊆ B.biUnion J, ex P (fun t => ∏ i ∈ F, ENNReal.ofReal (X t i)) =
      ∏ i ∈ F, ENNReal.ofReal (μ i)) :
    ex P (fun t => ENNReal.ofReal (∏ b ∈ B,
      (((∑ i ∈ J b, w b i * X t i) - c b)^2 + L b (X t)))) ≤
      ENNReal.ofReal (∏ b ∈ B, (quadraticBound (J b) (w b) C (c b) μ + L b μ)) := by
  let g := fun b x => quadraticBound (J b) (w b) C (c b) x + L b x
  have hag := AffineTest.prod B J g hd fun b hb =>
    (quadratic_affine (J b) (w b) C (c b)).add (ha b hb)
  have ht := hag.average P hp X μ (avg_of_products P hp X μ
    (fun t ht i hi => (hx t ht i hi).1) h hm)
  have hq (t) (ht : t ∈ P.support) (b) (hb : b ∈ B) :
      ((∑ i ∈ J b, w b i * X t i) - c b)^2 + L b (X t) ≤ g b (X t) := by
    unfold g quadraticBound
    apply add_le_add_left
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨h0,h1⟩ := hx t ht i (Finset.mem_biUnion.mpr ⟨b,hb,hi⟩)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) h0) (sub_nonneg.mpr h1)
  refine le_trans (ex_le_support _ (g := fun t => ENNReal.ofReal (∏ b ∈ B, g b (X t))) ?_) ?_
  · intro t ht
    exact ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀
      (fun b hb => add_nonneg (sq_nonneg _) (hl t ht b hb)) (hq t ht))
  · rw [ex_avg P hp _ (fun t ht => Finset.prod_nonneg fun b hb =>
      (add_nonneg (sq_nonneg _) (hl t ht b hb)).trans (hq t ht b hb)), ht]

#print axioms mixed_step
end
end NFALM.Analysis
