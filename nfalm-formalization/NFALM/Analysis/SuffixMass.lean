import NFALM.Analysis.Posterior
import NFALM.Interface.CachedMembership

/-! Suffix masses of subsets of NFA states. The sums are over words, so
overlapping languages of different successors are counted only once. -/
namespace NFALM.Analysis
open Program Interface
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Q] {h : ℕ}

theorem psi_nonneg (M : HMM Sym h) (a : Sym) (b : Option (Fin h)) (c : Fin h) :
    0 ≤ M.psi a b c := by
  cases b with
  | none => exact mul_nonneg (M.init_nonneg c) (M.emit_nonneg c a)
  | some b => exact mul_nonneg (M.trans_nonneg b c) (M.emit_nonneg c a)

theorem tailW_nonneg (M : HMM Sym h) (b : Option (Fin h)) (w : List Sym) :
    0 ≤ tailW M.toHMMParams b w :=
  Finset.sum_nonneg fun _ _ => pathWeight_nonneg M _ _ _

theorem suffixMass_nonneg (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ)
    (R : Finset Q) (b : Option (Fin h)) : 0 ≤ suffixMass A M k R b := by
  unfold suffixMass
  exact Finset.sum_nonneg fun _ _ => ite_nonneg (tailW_nonneg M _ _) le_rfl

theorem suffixMass_mono (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ)
    {R T : Finset Q} (hrt : R ⊆ T) (b : Option (Fin h)) :
    suffixMass A M k R b ≤ suffixMass A M k T b := by
  apply Finset.sum_le_sum
  intro y _
  have hi : (A.evalFrom R (List.ofFn y) ∩ A.accept).Nonempty →
      (A.evalFrom T (List.ofFn y) ∩ A.accept).Nonempty := by
    rw [cacheRow_correct, cacheRow_correct]
    rintro ⟨q,hq,h⟩
    exact ⟨q,hrt hq,h⟩
  split_ifs with hr ht <;> first | exact le_rfl | exact tailW_nonneg M _ _ | exact (ht (hi hr)).elim

theorem suffixMass_step (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ)
    (R : Finset Q) (b : Option (Fin h)) :
    suffixMass A M (k+1) R b = ∑ a : Sym, ∑ c : Fin h,
      M.psi a b c * suffixMass A M k (R.biUnion fun q => A.step q a) (some c) := by
  unfold suffixMass
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Sym)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : List.ofFn (Fin.consEquiv (fun _ : Fin (k+1) => Sym) (a,y)) = a :: List.ofFn y := by
    simp [Fin.consEquiv, List.ofFn_succ]
  rw [hy, tailW_cons]
  change (if (A.evalFrom (R.biUnion fun q => A.step q a) (List.ofFn y) ∩ A.accept).Nonempty then
    ∑ c : Fin h, M.psi a b c * tailW M.toHMMParams (some c) (List.ofFn y) else 0) = _
  by_cases hmem : (A.evalFrom (R.biUnion fun q => A.step q a) (List.ofFn y) ∩ A.accept).Nonempty <;> simp [hmem]

theorem edge_mass_le (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ)
    (q : Q) (b : Option (Fin h)) (a : Sym) (c : Fin h) {t : Q} (ht : t ∈ A.step q a) :
    M.psi a b c * suffixMass A M k {t} (some c) ≤ suffixMass A M (k+1) {q} b := by
  rw [suffixMass_step]
  simp only [Finset.singleton_biUnion]
  have hnon (a : Sym) (c : Fin h) :=
    mul_nonneg (psi_nonneg M a b c) (suffixMass_nonneg A M k (A.step q a) (some c))
  refine le_trans ?_ (Finset.single_le_sum
    (fun a _ => Finset.sum_nonneg (fun c _ => hnon a c)) (Finset.mem_univ a))
  refine le_trans ?_ (Finset.single_le_sum (fun c _ => hnon a c) (Finset.mem_univ c))
  exact mul_le_mul_of_nonneg_left (suffixMass_mono A M k (Finset.singleton_subset_iff.mpr ht) _)
    (psi_nonneg M a b c)

#print axioms edge_mass_le
theorem exists_pos_of_sum_pos {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! hn
  exact (not_lt_of_ge (Finset.sum_nonpos hn)) h

theorem suffixMass_pos_iff (A : Constraint Sym Q) (M : HMM Sym h)
    (k : ℕ) (R : Finset Q) (b : Option (Fin h)) :
    0 < suffixMass A M k R b ↔ ∃ q ∈ R, 0 < suffixMass A M k {q} b := by
  constructor
  · intro hp
    unfold suffixMass at hp
    obtain ⟨w,_,hw⟩ := exists_pos_of_sum_pos hp
    split_ifs at hw with ha
    · obtain ⟨q,hq,hq'⟩ := (cacheRow_correct A _ _).mp ha
      refine ⟨q,hq,?_⟩
      have ht : (A.evalFrom {q} (List.ofFn w) ∩ A.accept).Nonempty :=
        (cacheRow_correct A _ _).mpr ⟨q,by simp,hq'⟩
      unfold suffixMass
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun _ _ => ite_nonneg (tailW_nonneg M _ _) le_rfl) (Finset.mem_univ w))
      simpa [ht] using hw
    · exact (lt_irrefl _ hw).elim
  · rintro ⟨q,hq,hp⟩
    exact hp.trans_le (suffixMass_mono A M k (Finset.singleton_subset_iff.mpr hq) b)

theorem suffixMass_pos_step (A : Constraint Sym Q) (M : HMM Sym h)
    (k : ℕ) (q : Q) (b : Option (Fin h)) :
    0 < suffixMass A M (k+1) {q} b ↔
      ∃ a : Sym, ∃ t ∈ A.step q a, ∃ c : Fin h,
        0 < M.psi a b c ∧ 0 < suffixMass A M k {t} (some c) := by
  constructor
  · rw [suffixMass_step]
    simp only [Finset.singleton_biUnion]
    intro hp
    obtain ⟨a,_,ha⟩ := exists_pos_of_sum_pos hp
    obtain ⟨c,_,hc⟩ := exists_pos_of_sum_pos ha
    have hw := pos_of_mul_pos_right hc (psi_nonneg M a b c)
    have hψ := pos_of_mul_pos_left hc (suffixMass_nonneg A M k _ _)
    obtain ⟨t,ht,hpos⟩ := (suffixMass_pos_iff A M k _ _).mp hw
    exact ⟨a,t,ht,c,hψ,hpos⟩
  · rintro ⟨a,t,ht,c,hψ,hpos⟩
    exact (mul_pos hψ hpos).trans_le (edge_mass_le A M k q b a c ht)

theorem suffixMass_zero_depth (A : Constraint Sym Q) (M : HMM Sym h)
    (q : Q) (b : Option (Fin h)) :
    suffixMass A M 0 {q} b = if q ∈ A.accept then 1 else 0 := by
  simp [suffixMass, Constraint.evalFrom, tailW_nil, Finset.Nonempty]

theorem productive_iff_mass (A : Constraint Sym Q) (M : HMM Sym h) (k l n : ℕ)
    (hn : l + k = n) (hk : 0 < k) (q : Q) (b : Option (Fin h)) :
    productiveAux A M.toHMMParams n k (.mid l q) b = true ↔
    0 < suffixMass A M k {q} b := by
  induction k generalizing l q b with
  | zero => omega
  | succ k ih =>
    rw [productiveAux, decide_eq_true_eq, suffixMass_pos_step]
    by_cases hk0 : k = 0
    · subst k
      have he : l+1 = n := by omega
      simp only [Program.succ, he, lt_self_iff_false, ite_false, true_and,
        suffixMass_zero_depth]
      constructor
      · rintro ⟨a,u,hu,c,hc,_⟩
        split at hu
        · rename_i ht
          obtain ⟨t,ht⟩ := ht
          obtain ⟨ht,ha⟩ := Finset.mem_inter.mp ht
          exact ⟨a,t,ht,c,hc,by simp [ha]⟩
        · simp at hu
      · rintro ⟨a,t,ht,c,hc,ha⟩
        have ha' : t ∈ A.accept := by by_contra he; simp [he] at ha
        have hw : (A.step q a ∩ A.accept).Nonempty := ⟨t, Finset.mem_inter.mpr ⟨ht,ha'⟩⟩
        exact ⟨a,.final,by simp [hw],c,hc,by simp [productiveAux]⟩
    · have hl : l+1 < n := by omega
      simp only [Program.succ, ite_eq_left hl]
      constructor
      · rintro ⟨a,u,hu,c,hc,hp⟩
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
        exact ⟨a,t,ht,c,hc,(ih (l+1) (by omega) (by omega) t (some c)).mp hp⟩
      · rintro ⟨a,t,ht,c,hc,hp⟩
        exact ⟨a, .mid (l+1) t, Finset.mem_image_of_mem _ ht,c,hc,
          (ih (l+1) (by omega) (by omega) t (some c)).mpr hp⟩

#print axioms productive_iff_mass
variable [DecidableEq Sym]
theorem edges_iff_mass (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (hl : l < n) (q : Q) (b : Option (Fin h)) :
    (edges A M.toHMMParams n l q b).Nonempty ↔ 0 < suffixMass A M (n-l) {q} b := by
  rw [← productive_iff_mass A M (n-l) l n (by omega) (by omega) q b]
  rw [show n-l = (n-(l+1))+1 by omega, productiveAux, decide_eq_true_eq]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨a,_,hu⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u,hu,hc⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨c,hc,_⟩ := Finset.mem_image.mp hc
    exact ⟨a,u,hu,c,(Finset.mem_filter.mp hc).2⟩
  · rintro ⟨a,u,hu,c,hc⟩
    exact ⟨(a,u,c), Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨u,hu,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)⟩⟩⟩

theorem productive_filter_iff (A : Constraint Sym Q) (M : HMM Sym h)
    (n l : ℕ) (hl : l < n) (R : Finset Q) (b : Option (Fin h)) :
    (R.filter fun q => (edges A M.toHMMParams n l q b).Nonempty).Nonempty ↔
      0 < suffixMass A M (n-l) R b := by
  rw [suffixMass_pos_iff]
  simp only [Finset.filter_nonempty_iff, edges_iff_mass A M n l hl]

#print axioms productive_filter_iff
end NFALM.Analysis
