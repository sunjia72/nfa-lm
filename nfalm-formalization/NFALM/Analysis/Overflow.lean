import NFALM.Analysis.Uninterrupted
import NFALM.Interface.Counter

/-! Sample counts are monotone along the actual schedule. Every update
visits a previously untouched row, including when some layers are empty. -/
namespace NFALM.Analysis
open Program Interface
open scoped ENNReal Classical
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

omit [DecidableEq Sym] in
theorem schedule_unique (A : Constraint Sym Q) (n : ℕ) : (schedule A n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro l _
    exact List.Nodup.map (fun _ _ he => (Prod.mk.inj he).2) (Finset.sort_nodup _ _)
  · have h := (List.nodup_range (n := n)).reverse
    apply List.Pairwise.imp _ h
    intro l k hne
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy he
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact hne (Prod.mk.inj he).1.symm

theorem peak_total (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (valid : ∀ x ∈ todo, x.1 < n ∧ x.2 ∈ layerStates A x.1)
    (fresh : ∀ x ∈ todo, rowCount par s x.1 (.mid x.1 x.2) = 0)
    (uniq : todo.Nodup) (u : Rep Q ℝ Sym h × ℕ)
    (hu : u ∈ (uninterrupted A M n par todo s).support) :
    total A n par s ≤ total A n par u.1 ∧ u.2 ≤ total A n par u.1 := by
  induction todo generalizing s u with
  | nil =>
    rw [uninterrupted] at hu
    simp at hu
    subst u
    simp
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [uninterrupted, PMF.mem_support_bind_iff] at hu
    obtain ⟨t,ht,hu⟩ := hu
    rw [map_eq_bind, PMF.mem_support_bind_iff] at hu
    obtain ⟨v,hv,hu⟩ := hu
    simp at hu
    subst u
    have hs := estimate_local A M n l q par s t ht
    obtain ⟨hn,hnodup⟩ := List.nodup_cons.mp uniq
    have fresh' : ∀ x ∈ xs, rowCount par t x.1 (.mid x.1 x.2) = 0 := by
      rintro ⟨k,r⟩ hx
      have hne : UState.mid k r ≠ .mid l q := by
        intro he
        obtain ⟨rfl,rfl⟩ := UState.mid.inj he
        exact hn hx
      have hh := fresh (k,r) (List.mem_cons_of_mem _ hx)
      simp only [rowCount, hs _ hne] at hh ⊢
      exact hh
    obtain ⟨htv,hv'⟩ := ih t (fun x hx => valid x (List.mem_cons_of_mem _ hx)) fresh' hnodup v hv
    obtain ⟨hl,hq⟩ := valid (l,q) (by simp)
    have he := total_change A n l q par s t hl hq hs
    have hzero : rowCount par s l (.mid l q) = 0 := fresh (l,q) (by simp)
    exact ⟨le_trans (by omega) htv, max_le htv hv'⟩

theorem peak_schedule (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (u : Rep Q ℝ Sym h × ℕ)
    (hu : u ∈ (uninterrupted A M n par (schedule A n) Rep.init).support) :
    u.2 ≤ total A n par u.1 := by
  refine (peak_total A M n par (schedule A n) Rep.init ?_ ?_ (schedule_unique A n) u hu).2
  · intro x hx
    obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact ⟨by simpa using hl, by simpa using hq⟩
  · intro x _
    simp [rowCount, Rep.init, Node.default]

#print axioms peak_schedule
variable {Ω ι : Type}

noncomputable def goodCost (p : PMF Ω) (bad : Set Ω) (f : Ω → ℕ) : ℝ≥0∞ :=
  ex p (fun ω => if ω ∈ bad then 0 else (f ω : ℝ≥0∞))

theorem goodCost_add (p : PMF Ω) (bad : Set Ω) (f g : Ω → ℕ) :
    goodCost p bad (fun ω => f ω + g ω) = goodCost p bad f + goodCost p bad g := by
  unfold goodCost
  rw [← ex_add]
  congr 1
  funext ω
  by_cases h : ω ∈ bad <;> simp [h]

theorem goodCost_sum (p : PMF Ω) (bad : Set Ω) (I : Finset ι) (f : ι → Ω → ℕ) :
    goodCost p bad (fun ω => ∑ i ∈ I, f i ω) = ∑ i ∈ I, goodCost p bad (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [goodCost]
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [goodCost_add, ih]

theorem goodCost_list (p : PMF Ω) (bad : Set Ω) (L : List ι) (f : ι → Ω → ℕ)
    (c : ℝ≥0∞) (hc : ∀ i ∈ L, goodCost p bad (f i) ≤ c) :
    goodCost p bad (fun ω => (L.map fun i => f i ω).sum) ≤ L.length * c := by
  induction L with
  | nil => simp [goodCost]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [goodCost_add, add_mul, one_mul, add_comm _ c]
    exact add_le_add (hc a (by simp)) (ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)))

omit [DecidableEq Sym] in
theorem expected_total (p : PMF Ω) (bad : Set Ω) (A : Constraint Sym Q) (n : ℕ)
    (s : Ω → Rep Q ℝ Sym h) (par : Params ℝ) (hh : 0 < h) (c : ℝ≥0∞)
    (hc : ∀ l ∈ Finset.range (n+1), ∀ u ∈ layer A n l, ∀ b ∈ labels h l,
      ∀ r ∈ Finset.range (par.ns * par.nt),
      goodCost p bad (fun ω => (((s ω).node u b).S r).card) ≤ c) :
    goodCost p bad (fun ω => total A n par (s ω)) ≤
      cardQu A n * ((h : ℝ≥0∞) * ((par.ns * par.nt : ℕ) * c)) := by
  unfold total cardQu
  rw [goodCost_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [goodCost_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu => ?_
  have hlen : (labels h l).length ≤ h := by
    unfold labels; split <;> simp <;> omega
  refine le_trans (goodCost_list p bad (labels h l)
    (fun b ω => ∑ r ∈ Finset.range (par.ns * par.nt), (((s ω).node u b).S r).card)
    ((par.ns * par.nt : ℕ) * c) ?_) (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) zero_le)
  intro b hb
  rw [goodCost_sum]
  simpa using Finset.sum_le_sum (hc l hl u hu b hb)

#print axioms expected_total
omit [DecidableEq Sym] in
theorem overflow_from_peak (A : Constraint Sym Q) (P : PMF Ω)
    (state : Ω → Rep Q ℝ Sym h) (peak : Ω → ℕ)
    (n : ℕ) (par : Params ℝ) (hh : 0 < h) (hk : 0 < 1 + par.kappa)
    (hs : 0 < par.ns) (ht : 0 < par.nt)
    (hθ : 16 * (1+par.kappa) * par.ns * par.nt * h * cardQu A n ≤ (par.theta : ℝ))
    (hpeak : ∀ v ∈ P.support, peak v ≤ total A n par (state v)) (bad : Set Ω)
    (hc : ∀ l ∈ Finset.range (n+1), ∀ u ∈ layer A n l, ∀ b ∈ labels h l,
      ∀ r ∈ Finset.range (par.ns * par.nt),
      goodCost P bad
        (fun v => (((state v).node u b).S r).card) ≤ ENNReal.ofReal (1 + par.kappa)) :
    P.toOuterMeasure
      {v | v ∉ bad ∧ par.theta ≤ peak v} ≤ ENNReal.ofReal (1/16) := by
  have hq : 0 < cardQu A n := by
    unfold cardQu
    rw [Finset.sum_range_succ]
    simp [layer]
  let C := (1+par.kappa) * par.ns * par.nt * h * cardQu A n
  have hC : 0 < C := by unfold C; positivity
  have hθ' : 16 * C ≤ (par.theta : ℝ) := by unfold C; linarith
  refine overflow_of_expectation P bad peak par.theta C hC hθ' ?_
  have htot := expected_total P bad A n state par hh
    (ENNReal.ofReal (1+par.kappa)) hc
  refine le_trans ?_ (htot.trans_eq ?_)
  · apply ENNReal.tsum_le_tsum
    intro v
    by_cases hv : v ∈ P.support
    · apply mul_le_mul_of_nonneg_left _ zero_le
      beta_reduce
      split
      · exact le_rfl
      · exact Nat.cast_le.mpr (hpeak v hv)
    · have hz : P v = 0 := not_ne_iff.mp fun h => hv ((PMF.mem_support_iff _ _).mpr h)
      simp [hz]
  · unfold C
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hk.le]
    simp only [ENNReal.ofReal_natCast, Nat.cast_mul]
    ring

theorem overflow_from_rows (A : Constraint Sym Q) (M : HMMParams ℝ Sym h)
    (n : ℕ) (par : Params ℝ) (hh : 0 < h) (hk : 0 < 1 + par.kappa)
    (hs : 0 < par.ns) (ht : 0 < par.nt)
    (hθ : 16 * (1+par.kappa) * par.ns * par.nt * h * cardQu A n ≤ (par.theta : ℝ))
    (bad : Set (Rep Q ℝ Sym h))
    (hc : ∀ l ∈ Finset.range (n+1), ∀ u ∈ layer A n l, ∀ b ∈ labels h l,
      ∀ r ∈ Finset.range (par.ns * par.nt),
      goodCost (uninterrupted A M n par (schedule A n) Rep.init) {v | v.1 ∈ bad}
        (fun v => ((v.1.node u b).S r).card) ≤ ENNReal.ofReal (1 + par.kappa)) :
    (uninterrupted A M n par (schedule A n) Rep.init).toOuterMeasure
      {v | v.1 ∉ bad ∧ par.theta ≤ v.2} ≤ ENNReal.ofReal (1/16) := by
  exact overflow_from_peak A _ Prod.fst Prod.snd n par hh hk hs ht hθ
    (peak_schedule A M n par) {v | v.1 ∈ bad} hc

#print axioms overflow_from_rows
end NFALM.Analysis
