import NFALM.Analysis.Complexity

/-!
The cached version of precomputation computes all columns before the
first state update at a layer (time appendix, cached algorithm). Count
child row occurrences once at layer entry, independently of how many
columns are later used. A repeated suffix can occupy several samples,
so this counts at least as many rows as a deduplicated cache.
-/
namespace NFALM.Analysis
open Program Interface
open scoped Classical
noncomputable section

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

/-- The first pair is the ordinary scan trace. The last count is the
input size of all eager cache computations. The cursor is initially n,
then records the most recently visited layer. Empty layers have no
columns and need no multiplication. -/
def cacheScan (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ) :
    List (ℕ × Q) → Rep Q ℝ Sym h → ℕ → PMF ((Rep Q ℝ Sym h × ℕ) × ℕ)
  | [], s, _ => PMF.pure ((s,0),0)
  | (l,q) :: xs, s, cursor =>
    let c := layerRowCount A n p s (l+1)
    let e := if l < cursor then c else 0
    (estimateAndSample pmfRandom A M n p l q s).bind fun t =>
      if p.theta ≤ total A n p t then PMF.pure (({ t with fail := true },c),e)
      else (cacheScan A M n p xs t l).map fun v => ((v.1.1,c+v.1.2),e+v.2)

theorem cacheScan_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (p : Params ℝ)
    (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (cursor : ℕ) :
    (cacheScan A M n p xs s cursor).map Prod.fst = scanned A M n p xs s := by
  induction xs generalizing s cursor with
  | nil => simp [cacheScan,scanned,PMF.pure_map]
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [cacheScan,scanned,PMF.map_bind]
    congr 1
    funext t
    dsimp only
    split
    · rw [PMF.pure_map]
    · rw [← ih t l,PMF.map_comp,PMF.map_comp]
      rfl

/-- The rows above the cursor have already been available to earlier
cache computations. They are immutable for the remaining schedule. -/
def pastRows (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ) (s : Rep Q ℝ Sym h)
    (cursor : ℕ) :=
  ∑ k ∈ (Finset.range (n+1)).filter (cursor < ·), layerRowCount A n p s k

omit [DecidableEq Sym] in
theorem pastRows_step (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ) (s : Rep Q ℝ Sym h)
    (l cursor : ℕ) (hl : l < n) (hc : l ≤ cursor) :
    (if l < cursor then layerRowCount A n p s (l+1) else 0) + pastRows A n p s cursor ≤
    pastRows A n p s l := by
  by_cases hlt : l < cursor
  · rw [ite_eq_left hlt]
    let T := (Finset.range (n+1)).filter (l < ·)
    have hm : l+1 ∈ T := by simp [T,hl]
    have hs : (Finset.range (n+1)).filter (cursor < ·) ⊆ T.erase (l+1) := by
      intro i hi
      obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hi,by omega⟩⟩
    change _ ≤ ∑ k ∈ T, layerRowCount A n p s k
    rw [← Finset.add_sum_erase _ _ hm]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset hs) _
  · have : l = cursor := by omega
    simp [this]

theorem pastRows_unchanged (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (p : Params ℝ) (s t : Rep Q ℝ Sym h) (l : ℕ) (q : Q)
    (ht : t ∈ (estimateAndSample pmfRandom A M n p l q s).support) :
    pastRows A n p s l = pastRows A n p t l := by
  apply Finset.sum_congr rfl
  intro k hk
  have hlt := (Finset.mem_filter.mp hk).2
  apply Finset.sum_congr rfl
  intro u hu
  have hn : u ≠ .mid l q := by
    rintro rfl
    exact hlt.ne' (layer_mid_index A n l k q hu)
  simp only [rowCount,estimate_local A M n l q p s t ht u hn]

/-- The budget test comes after a state update. If that update fails,
its input layer was still in budget. All columns of its layer have
already been accounted for, including columns for unvisited states. -/
theorem cacheScan_bound (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (p : Params ℝ) (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (cursor B : ℕ)
    (hb : p.theta ≤ B) (hs : total A n p s ≤ B)
    (hc : ∀ x ∈ xs, x.1 < n ∧ x.1 ≤ cursor)
    (hd : xs.Pairwise (fun x y => y.1 ≤ x.1))
    (v : (Rep Q ℝ Sym h × ℕ) × ℕ) (hv : v ∈ (cacheScan A M n p xs s cursor).support) :
    v.2 + pastRows A n p s cursor ≤ B := by
  have hrow (s : Rep Q ℝ Sym h) (l : ℕ) : pastRows A n p s l ≤ total A n p s := by
    unfold pastRows
    change _ ≤ ∑ k ∈ Finset.range (n+1), layerRowCount A n p s k
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  induction xs generalizing s cursor v with
  | nil =>
    simp [cacheScan] at hv
    subst v
    simpa using (hrow s cursor).trans hs
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    obtain ⟨hl,hc'⟩ := hc (l,q) (by simp)
    have he := pastRows_step A n p s l cursor hl hc'
    obtain ⟨hx,hd⟩ := List.pairwise_cons.mp hd
    rw [cacheScan,PMF.mem_support_bind_iff] at hv
    obtain ⟨t,ht,hv⟩ := hv
    split at hv
    · simp at hv
      subst v
      exact he.trans ((hrow s l).trans hs)
    · rename_i hlt
      rw [PMF.mem_support_map_iff] at hv
      obtain ⟨w,hw,rfl⟩ := hv
      have hr := ih t l (le_trans (le_of_not_ge hlt) hb)
        (fun x h => ⟨(hc _ (List.mem_cons_of_mem _ h)).1,hx x h⟩) hd w hw
      rw [pastRows_unchanged A M n p s t l q ht] at he
      dsimp only
      omega

variable [Fintype Q]

def cachedPrecompute (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  let p := thePar (h := h) A n ε δ
  ofFnM p.nu fun _ => cacheScan A M.toHMMParams n p (schedule A n) Rep.init n

omit [Fintype Q] in
theorem cachedPrecompute_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :
    (cachedPrecompute A M n ε δ).map (fun v j => (v j).1) = timedPrecompute A M n ε δ := by
  let p := thePar (h := h) A n ε δ
  have hm := ofFnM_map p.nu
    (fun _ => cacheScan A M.toHMMParams n p (schedule A n) Rep.init n) (fun _ => Prod.fst)
  simp only [cacheScan_eq] at hm
  exact hm.symm

omit [Fintype Q] in
theorem cached_rows_le (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (hn : 0 < n)
    (ε δ : ℝ) (v : Fin (thePar (h := h) A n ε δ).nu → (Rep Q ℝ Sym h × ℕ) × ℕ)
    (hv : v ∈ (cachedPrecompute A M n ε δ).support) (j : Fin (thePar (h := h) A n ε δ).nu) :
    (v j).2 ≤ (thePar (h := h) A n ε δ).theta +
      h * ((thePar (h := h) A n ε δ).ns * (thePar (h := h) A n ε δ).nt) := by
  let p := thePar (h := h) A n ε δ
  have hm := marginal_support hv (fun v => v j) (ofFnM_marginal p.nu
    (fun _ => cacheScan A M.toHMMParams n p (schedule A n) Rep.init n) j)
  have hi : total A n p (Rep.init (h := h)) ≤ p.theta + h*(p.ns*p.nt) := by
    rw [initial_rows A n h hn]
    exact Nat.le_add_left _ _
  have hc : ∀ x ∈ schedule A n, x.1 < n ∧ x.1 ≤ n := by
    rintro ⟨l,q⟩ hx
    have hl := ((mem_schedule_iff A n l q).mp hx).1
    exact ⟨hl,hl.le⟩
  have hu := cacheScan_bound A M.toHMMParams n p _ _ n _ (Nat.le_add_right _ _) hi hc
    (schedule_desc A n) _ hm
  exact le_trans (Nat.le_add_right _ _) hu

/-- Each row occurrence is budgeted for every token and the full
m-by-m matrix-vector product at layer entry. -/
def eagerWork (_A : Constraint Sym Q) (_n : ℕ) {N : ℕ}
    (v : Fin N → (Rep Q ℝ Sym h × ℕ) × ℕ) : ℝ :=
  ∑ j, (Fintype.card Sym:ℝ) * (Fintype.card Q:ℝ)^2 * (v j).2

theorem eagerWork_bound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (hn : 0 < n)
    (hh : 0 < h) (ε δ : ℝ) (he : 0 < ε)
    (v : Fin (thePar (h := h) A n ε δ).nu → (Rep Q ℝ Sym h × ℕ) × ℕ)
    (hv : v ∈ (cachedPrecompute A M n ε δ).support) :
    eagerWork A n v ≤ 65*((thePar (h := h) A n ε δ).nu:ℝ)*Fintype.card Sym*n*
      (Fintype.card Q:ℝ)^3*h^2*slots (thePar (h := h) A n ε δ) := by
  let p := thePar (h := h) A n ε δ
  have hm : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hp : 0 ≤ slots p := zero_le_one.trans (slots_pos p)
  have hc (j : Fin p.nu) : ((v j).2:ℝ) ≤ 65*(n:ℝ)*Fintype.card Q*h*slots p := by
    refine le_trans ?_ (storage_bound _ _ _ _ ε δ hn hm hh (cardQu_upper A n) he)
    exact_mod_cast cached_rows_le A M n hn ε δ v hv j
  have hx := dim_mono (by positivity : 0 ≤ 65*(n:ℝ)*Fintype.card Q*h*slots p) hh'
  unfold eagerWork
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left ((hc j).trans hx)
      (by positivity : 0 ≤ (Fintype.card Sym:ℝ)*(Fintype.card Q:ℝ)^2))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by unfold p; ring)

#print axioms cachedPrecompute_eq
#print axioms cached_rows_le
#print axioms eagerWork_bound

end
end NFALM.Analysis
