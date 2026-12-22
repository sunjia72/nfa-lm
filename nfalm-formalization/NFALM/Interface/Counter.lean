import NFALM.Model.Run

/-! Incremental accounting for the sample budget. Only the row just visited
can change. This identity allows updating the count without rescanning the
other layers or assuming the old row was empty. -/
namespace NFALM.Interface
open Program
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

def rowCount (par : Params ℝ) (rep : Rep Q ℝ Sym h) (l : ℕ) (u : UState Q) : ℕ :=
  ((labels h l).map fun b =>
    ∑ r ∈ Finset.range (par.ns * par.nt), ((rep.node u b).S r).card).sum

theorem change_sum {ι : Type} (s : Finset ι) (i : ι) (hi : i ∈ s) (f g : ι → ℕ)
    (h : ∀ j ∈ s, j ≠ i → f j = g j) :
    (∑ j ∈ s, f j) + g i = (∑ j ∈ s, g j) + f i := by
  classical
  have he : ∑ j ∈ s.erase i, f j = ∑ j ∈ s.erase i, g j := by
    exact Finset.sum_congr rfl (fun j hj => h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase s f hi, ← Finset.add_sum_erase s g hi, he]
  omega

omit [DecidableEq Sym] in
theorem layer_mid_index (A : Constraint Sym Q) (n l k : ℕ) (q : Q)
    (hu : UState.mid l q ∈ layer A n k) : k = l := by
  unfold layer at hu
  split at hu
  · obtain ⟨_,_,he⟩ := Finset.mem_image.mp hu
    exact (UState.mid.inj he).1
  · split at hu <;> simp at hu

theorem total_change (A : Constraint Sym Q) (n l : ℕ) (q : Q) (par : Params ℝ)
    (s t : Rep Q ℝ Sym h) (hl : l < n) (hq : q ∈ layerStates A l)
    (hs : ∀ u, u ≠ .mid l q → ∀ b, s.node u b = t.node u b) :
    total A n par t + rowCount par s l (.mid l q) =
    total A n par s + rowCount par t l (.mid l q) := by
  let f := fun (r : Rep Q ℝ Sym h) (k : ℕ) => ∑ u ∈ layer A n k, rowCount par r k u
  have hu : UState.mid l q ∈ layer A n l := by
    rw [layer, ite_eq_left hl]
    exact Finset.mem_image_of_mem _ hq
  have he (k : ℕ) (u : UState Q) (hne : u ≠ .mid l q) :
      rowCount par s k u = rowCount par t k u := by simp only [rowCount, hs u hne]
  have hrow : f s l + rowCount par t l (.mid l q) = f t l + rowCount par s l (.mid l q) :=
    change_sum _ _ hu _ _ fun u _ hne => he l u hne
  have htotal : total A n par s + f t l = total A n par t + f s l := by
    apply change_sum (Finset.range (n+1)) l (Finset.mem_range.mpr (by omega)) (f s) (f t)
    intro k _ hk
    exact Finset.sum_congr rfl fun u hu => he k u (fun H => hk (layer_mid_index A n l k q (H ▸ hu)))
  omega

theorem estimate_local (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n l : ℕ)
    (q : Q) (par : Params ℝ) (s t : Rep Q ℝ Sym h)
    (ht : t ∈ (estimateAndSample pmfRandom A M n par l q s).support) :
    ∀ u, u ≠ .mid l q → ∀ b, s.node u b = t.node u b := by
  unfold estimateAndSample at ht
  generalize labels h l = bs at ht
  induction bs generalizing s with
  | nil =>
    change t ∈ (PMF.pure s).support at ht
    simp at ht
    subst t
    exact fun _ _ _ => rfl
  | cons b bs ih =>
    rw [List.foldlM_cons] at ht
    simp only [show (fun {X Y : Type} (p : PMF X) (f : X → PMF Y) => p >>= f) =
      (fun {X Y : Type} (p : PMF X) (f : X → PMF Y) => p.bind f) from rfl] at ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨r,hr,ht⟩ := ht
    rw [PMF.mem_support_bind_iff] at hr
    obtain ⟨v,_,hv⟩ := hr
    change r ∈ (PMF.pure ({ s with node := fun u b' => if u = .mid l q ∧ b' = b then v else s.node u b' })).support at hv
    simp at hv
    subst r
    intro u hu b'
    rw [← ih _ ht u hu b']
    simp [hu]

/-- A forward pass that updates its counter by the difference of the two row sizes. -/
noncomputable def countedRun (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) : List (ℕ × Q) → Rep Q ℝ Sym h → ℕ → PMF (Rep Q ℝ Sym h)
  | [], s, _ => PMF.pure s
  | (l,q) :: tail, s, c =>
    (estimateAndSample pmfRandom A M n par l q s).bind fun t =>
      let c' := c + rowCount par t l (.mid l q) - rowCount par s l (.mid l q)
      if par.theta ≤ c' then PMF.pure { t with fail := true }
      else countedRun A M n par tail t c'

theorem countedRun_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (valid : ∀ x ∈ todo, x.1 < n ∧ x.2 ∈ layerStates A x.1) :
    countedRun A M n par todo s (total A n par s) = runRep pmfRandom A M n par todo s := by
  induction todo generalizing s with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨l,q⟩ := x
    obtain ⟨hl,hq⟩ := valid (l,q) (by simp)
    rw [countedRun, runRep]
    apply PMF.ext
    intro y
    rw [show ∀ {X Y : Type} (p : PMF X) (f : X → PMF Y), (p >>= f) = p.bind f from
      fun _ _ => rfl, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun t => ?_
    by_cases ht : t ∈ (estimateAndSample pmfRandom A M n par l q s).support
    · have he := total_change A n l q par s t hl hq (estimate_local A M n l q par s t ht)
      have hc : total A n par s + rowCount par t l (.mid l q) - rowCount par s l (.mid l q) =
          total A n par t := by omega
      dsimp only
      rw [hc, ih t (fun x hx => valid x (List.mem_cons_of_mem _ hx))]
      rfl
    · have hz : estimateAndSample pmfRandom A M n par l q s t = 0 :=
        not_ne_iff.mp (fun hh => ht ((PMF.mem_support_iff _ _).mpr hh))
      simp only [hz, zero_mul]

theorem counted_schedule_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (s : Rep Q ℝ Sym h) :
    countedRun A M n par (schedule A n) s (total A n par s) =
      runRep pmfRandom A M n par (schedule A n) s := by
  apply countedRun_eq
  intro x hx
  obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact ⟨by simpa using hl, by simpa using hq⟩

#print axioms counted_schedule_eq
end NFALM.Interface
