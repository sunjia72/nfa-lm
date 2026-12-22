import NFALM.Analysis.FullHistory
import NFALM.Analysis.BatchMoment

namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem initial_step (A : Constraint Sym Q) (M : HMM Sym h) (par : Params ℝ)
    (hk : par.kappa < 1) (T : Target Q h) (hw : 0 < T.mass A M)
    (B : Finset (Fin par.nt)) (f : PathMap Sym Q h)
    (ha : ∀ z ∈ T.atoms A M, (f z).d + T.bias = 1)
    (s : Rep Q ℝ Sym h) (ρ : ℝ) (hr : (1-par.kappa)/T.mass A M ≤ ρ)
    (K : PMF (Batch Sym h)) (hK : K.support.Finite)
    (he : ∀ F : Finset (Row par × Atom Sym h), (∀ i ∈ F, i.2 ∈ T.atoms A M) →
      ex K (fun t => ∏ i ∈ F, ENNReal.ofReal (batchHit par ρ t (T.weight M) i)) =
        ∏ i ∈ F, ENNReal.ofReal (readPath M par f s i)) :
    ex K (fun t => blockProduct par B (T.atoms A M) (T.weight M) (fun _ => 0)
      (T.mass A M) (batchHit par ρ t (T.weight M))) ≤ pathProduct A M par T B f s := by
  let U := T.atoms A M
  have hu (z) (hz : z ∈ U) : 0 < T.weight M z := ((words_mem A M _ _ _ z).mp hz).2.2.2
  have hk' := sub_pos.mpr hk
  let C := fun z => T.price A M par / T.weight M z
  apply block_step K hK par B U (fun _ => True) id (T.weight M) (fun _ => 0)
    (fun z => (((f z).d + T.bias : ℕ) : ℝ) * T.price A M par) (T.mass A M) (T.price A M par)
    (fun _ => 0) (readPath M par f s) (batchHit par ρ · (T.weight M))
    (batchHit par ρ · (T.weight M)) (readPath M par f s) C
  · exact fun z hz => (hu z hz).le
  · exact fun _ _ => le_rfl
  · exact fun _ => le_rfl
  · simp
  · simp
  · intro z hz; simp [ha z hz]
  · simp only [Finset.image_id,Finset.filter_true]
    intro z hz
    have hz' := hu z hz
    have aux {α : Type} (S : Finset α) (f : α → ℝ) (a : α) (h : a ∈ S) : pushWeight S id f a = f a := by
      unfold pushWeight
      rw [Finset.sum_eq_single a]
      · intro x hx hn; exact (hn (Finset.mem_filter.mp hx).2).elim
      · intro hn; exact (hn (Finset.mem_filter.mpr ⟨h,rfl⟩)).elim
    have he := aux U (T.weight M) z hz
    rw [he]
    exact (mul_div_cancel₀ _ hz'.ne').le
  · simp only [Finset.image_id,Finset.filter_true]
    intro t ht r z hz
    have hz' := hu z hz
    have hr' := (div_pos hk' hw).trans_le hr
    have hp := div_pos (div_pos hw hk') hz'
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    unfold batchHit normalizedHit
    split
    · rw [ENNReal.toReal_ofReal (by positivity)]
      unfold C Target.price
      rw [← one_div,← div_mul_eq_div_div,div_le_div_iff₀ (mul_pos hr' hz') (mul_pos hk' hz')]
      rw [one_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hw).mp hr) hz'.le
    · rw [ENNReal.toReal_zero]; exact hp.le
  · exact fun _ => ENNReal.toReal_nonneg
  · simp only [Finset.image_id,Finset.filter_true]
    exact he

theorem witness_from_paths {Ω : Type} (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (hk : par.kappa < 1) (hn : 0 < par.ns)
    (T : Target Q h) (hw : 0 < T.mass A M) (ht : T.k + T.bias ≤ n+1)
    (D : Available Q h) (P : RepLaw Sym Q h) (hp : SamplerInv A M n par D P)
    (f : PathMap Sym Q h) (hf : ValidPaths A M n T D f)
    (ha : ∀ z ∈ T.atoms A M, (f z).d + T.bias = 1)
    (ρ : Rep Q ℝ Sym h → ℝ) (hr : ∀ s ∈ P.support, (1-par.kappa)/T.mass A M ≤ ρ s)
    (K : Rep Q ℝ Sym h → PMF (Batch Sym h)) (hK : ∀ s, (K s).support.Finite)
    (hs : ∀ s ∈ P.support, ∀ t ∈ (K s).support, ∀ r : Row par, t.getD r.val ∅ ⊆ T.atoms A M)
    (he : ∀ s ∈ P.support, ∀ F : Finset (Row par × Atom Sym h), (∀ i ∈ F, i.2 ∈ T.atoms A M) →
      ex (K s) (fun t => ∏ i ∈ F, ENNReal.ofReal (batchHit par (ρ s) t (T.weight M) i)) =
        ∏ i ∈ F, ENNReal.ofReal (readPath M par f s i))
    (Z : PMF Ω) (score : Ω → ℝ)
    (hlaw : (P.bind fun s => (K s).map (batchMedian par (ρ s))) = Z.map score) :
    MomentWitness Z n par (T.mass A M) score := by
  apply batch_witness P K par hk hn n ρ (fun s h =>
    (div_pos (sub_pos.mpr hk) hw).trans_le (hr s h)) (T.weight M) (T.atoms A M)
    (T.mass A M) (fun z hz => ((words_mem A M _ _ _ z).mp hz).2.2.2) hs Z score hlaw
  intro B
  exact le_trans (ex_le_support _ fun s h => initial_step A M par hk T hw B f ha s _
    (hr s h) _ (hK s) (he s h)) (hp.paths T ht B f hf)

omit [Fintype Sym] in
theorem batchHit_real (par : Params ℝ) (ρ : ℝ) (t : Batch Sym h) (w : Atom Sym h → ℝ)
    (z : Row par × Atom Sym h) :
    ENNReal.ofReal (batchHit par ρ t w z) = normalizedHit (t.getD z.1.val ∅) z.2 (ρ * w z.2) := by
  apply ENNReal.ofReal_toReal
  unfold normalizedHit
  split <;> finiteness

#print axioms witness_from_paths
end
end NFALM.Analysis
