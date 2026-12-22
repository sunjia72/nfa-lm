import NFALM.Analysis.OracleInvariant

/-! Charge the cache and the expansion loop by the size of the child layer
at entry to each scheduled call. A failing update is charged in full, but
its output is never scanned. -/
namespace NFALM.Analysis
open Program Interface
open scoped Classical
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}
noncomputable section

def layerRowCount (A : Constraint Sym Q) (n : ℕ) (par : Params ℝ) (s : Rep Q ℝ Sym h) (k : ℕ) :=
  ∑ u ∈ layer A n k, rowCount par s k u

def scanned (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (par : Params ℝ) :
    List (ℕ × Q) → Rep Q ℝ Sym h → PMF (Rep Q ℝ Sym h × ℕ)
  | [], s => PMF.pure (s,0)
  | (l,q) :: xs, s =>
    (estimateAndSample pmfRandom A M n par l q s).bind fun t =>
      let c := layerRowCount A n par s (l+1)
      if par.theta ≤ total A n par t then PMF.pure ({ t with fail := true },c)
      else (scanned A M n par xs t).map fun v => (v.1,c+v.2)

theorem scanned_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) :
    (scanned A M n par xs s).map Prod.fst = runRep pmfRandom A M n par xs s := by
  induction xs generalizing s with
  | nil => simp [scanned,runRep,pmf_pure_eq,PMF.pure_map]
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [scanned,runRep,pmf_bind_eq,PMF.map_bind]
    congr 1
    funext t
    dsimp only
    split
    · simp [pmf_pure_eq,PMF.pure_map]
    · rw [PMF.map_comp]
      exact ih t

def scanCharge (A : Constraint Sym Q) (n : ℕ) (par : Params ℝ) (s : Rep Q ℝ Sym h)
    (xs : List (ℕ × Q)) := (xs.map fun x => layerRowCount A n par s (x.1+1)).sum

/-- A single in-budget snapshot accounts for all child layers read, even
when the repetition terminates in the middle of a layer. -/
theorem snapshot (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (B : ℕ)
    (hb : par.theta ≤ B) (hs : total A n par s ≤ B)
    (hd : xs.Pairwise (fun x y => y.1 ≤ x.1))
    (v : Rep Q ℝ Sym h × ℕ) (hv : v ∈ (scanned A M n par xs s).support) :
    (v.1.fail = false → total A n par v.1 ≤ B) ∧
    ∃ r : Rep Q ℝ Sym h, total A n par r ≤ B ∧ v.2 ≤ scanCharge A n par r xs ∧
      ∀ k, (∀ x ∈ xs, x.1 < k) → layerRowCount A n par s k = layerRowCount A n par r k := by
  induction xs generalizing s v with
  | nil =>
    simp [scanned] at hv
    subst v
    exact ⟨fun _ => hs, s,hs,le_rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    obtain ⟨hl,hd⟩ := List.pairwise_cons.mp hd
    rw [scanned,PMF.mem_support_bind_iff] at hv
    obtain ⟨t,ht,hv⟩ := hv
    dsimp only at hv
    split at hv
    · simp at hv
      subst v
      refine ⟨by simp, s,hs,?_,fun _ _ => rfl⟩
      simp [scanCharge]
    · rename_i hlt
      rw [PMF.mem_support_map_iff] at hv
      obtain ⟨w,hw,rfl⟩ := hv
      obtain ⟨honline,r,hr,hc,he⟩ := ih t (le_trans (le_of_not_ge hlt) hb) hd w hw
      have eq (k : ℕ) (hk : l < k) : layerRowCount A n par s k = layerRowCount A n par r k := by
        rw [← he k (fun x hx => lt_of_le_of_lt (hl x hx) hk)]
        apply Finset.sum_congr rfl
        intro u hu
        have hn : u ≠ .mid l q := by
          rintro rfl
          exact hk.ne' (layer_mid_index A n l k q hu)
        simp only [rowCount,estimate_local A M n l q par s t ht u hn]
      refine ⟨honline,r,hr,?_,fun k hk => eq k (hk (l,q) (by simp))⟩
      simp only [scanCharge,List.map_cons,List.sum_cons,eq _ (Nat.lt_succ_self l)]
      exact Nat.add_le_add_left hc _

omit [DecidableEq Sym] in
theorem scanCharge_le [Fintype Q] (A : Constraint Sym Q) (n : ℕ) (par : Params ℝ)
    (r : Rep Q ℝ Sym h) : scanCharge A n par r (schedule A n) ≤ Fintype.card Q * total A n par r := by
  let f := fun x : ℕ × Q => layerRowCount A n par r (x.1+1)
  have hs : (schedule A n).toFinset ⊆ Finset.range n ×ˢ (Finset.univ : Finset Q) := by
    rintro ⟨l,q⟩ hx
    simp [mem_schedule_iff] at hx
    simp [hx.1]
  change ((schedule A n).map f).sum ≤ _
  rw [← List.sum_toFinset _ (schedule_unique A n)]
  refine (Finset.sum_le_sum_of_subset hs).trans ?_
  rw [Finset.sum_product]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  change _ ≤ ∑ l ∈ Finset.range (n+1), layerRowCount A n par r l
  rw [Finset.sum_range_succ']
  omega

omit [DecidableEq Sym] in
theorem initial_rows (A : Constraint Sym Q) (n h : ℕ) (hn : 0 < n) (par : Params ℝ) :
    total A n par (Rep.init (h := h)) = h * (par.ns * par.nt) := by
  change (∑ l ∈ Finset.range (n+1), layerRowCount A n par (Rep.init (h := h)) l) = _
  rw [Finset.sum_range_succ,Finset.sum_eq_zero]
  · simp [layerRowCount,layer,rowCount,labels,hn.ne',Rep.init,Node.terminal,Function.comp_def,List.map_const',List.sum_replicate]
  · intro l hl
    rw [layerRowCount,layer,ite_eq_left (Finset.mem_range.mp hl)]
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hu
    simp [rowCount,Rep.init,Node.default]
end
end NFALM.Analysis
