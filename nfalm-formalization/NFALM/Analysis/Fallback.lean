import NFALM.Analysis.Distribution
namespace NFALM.Analysis
open Program
open scoped Classical
noncomputable section
variable {Sym Q : Type} [LinearOrder Sym] [Fintype Sym] [LinearOrder Q] [Fintype Q] {h : ℕ}

def viable (A : Constraint Sym Q) (S : Finset Q) (k : ℕ) :=
  (S ∩ coReach A k).Nonempty

theorem viable_succ (A : Constraint Sym Q) (S : Finset Q) (k : ℕ) :
    viable A S (k+1) ↔ ∃ a, viable A (A.evalFrom S [a]) k := by
  unfold viable
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨hs,hc⟩ := Finset.mem_inter.mp hq
    rw [coReach] at hc
    obtain ⟨a,r,hr⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨hr,ht⟩ := Finset.mem_inter.mp hr
    exact ⟨a,r,Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hs,hr⟩,ht⟩⟩
  · rintro ⟨a,r,hr⟩
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hr
    simp only [Constraint.evalFrom,List.foldl_cons,List.foldl_nil] at hs
    obtain ⟨q,hq,hr⟩ := Finset.mem_biUnion.mp hs
    refine ⟨q,Finset.mem_inter.mpr ⟨hq,?_⟩⟩
    rw [coReach]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,r,Finset.mem_inter.mpr ⟨hr,ht⟩⟩

theorem viable_word (A : Constraint Sym Q) (S : Finset Q) (y : List Sym)
    (hy : (A.evalFrom S y ∩ A.accept).Nonempty) : viable A S y.length := by
  induction y generalizing S with
  | nil => simpa [viable,coReach,Constraint.evalFrom] using hy
  | cons a y ih => exact (viable_succ A S _).mpr ⟨a,ih _ hy⟩

theorem completion_step (A : Constraint Sym Q) (S : Finset Q) (k : ℕ)
    (hv : viable A S (k+1)) :
    ∃ a, completion A (k+1) S = a :: completion A k (A.evalFrom S [a]) ∧
      viable A (A.evalFrom S [a]) k := by
  obtain ⟨a,ha⟩ := (viable_succ A S k).mp hv
  rw [completion]
  dsimp only
  split
  · rename_i hc
    exact ⟨_,rfl,(Finset.mem_filter.mp (Finset.min'_mem _ hc)).2⟩
  · rename_i hc
    exact (hc ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩).elim

def fixedFallback (A : Constraint Sym Q) (n : ℕ) (p : Kernel Sym) : Kernel Sym where
  prob k x a := if hc : (completion A (n-k) (A.evalFrom {A.start} (List.ofFn x))) ≠ [] then
    if a = (completion A (n-k) (A.evalFrom {A.start} (List.ofFn x))).head hc then 1 else 0
    else p.prob k x a
  nonneg k x a := by split; · split <;> norm_num
                     exact p.nonneg _ _ _
  total k x := by split; · simp
                  exact p.total _ _

theorem viable_of_completion (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (x : List Sym)
    (hx : completionProb A M n x ≠ 0) :
    viable A (A.evalFrom {A.start} x) (n-x.length) := by
  unfold completionProb at hx
  split at hx
  · rename_i he
    have hm : x ∈ A.lang n := by
      by_contra h
      exact hx (Set.indicator_of_notMem h _)
    rw [he,Nat.sub_self,viable,coReach]
    exact hm.2
  · split at hx
    · contradiction
    by_contra hv
    apply hx
    rw [Finset.sum_eq_zero,zero_div]
    intro s _
    apply Set.indicator_of_notMem
    intro hm
    have hy := hm.2
    simp only [Constraint.evalFrom,List.foldl_append] at hy
    have hh := viable_word A (A.evalFrom {A.start} x) (List.ofFn s) hy
    rw [List.length_ofFn] at hh
    exact hv hh

theorem fallback_step (A : Constraint Sym Q) (p : Kernel Sym) (n k : ℕ) (hk : k < n)
    (x : Fin k → Sym) (a : Sym)
    (hv : viable A (A.evalFrom {A.start} (List.ofFn x)) (n-k))
    (ha : (fixedFallback A n p).prob k x a ≠ 0) :
    viable A (A.evalFrom {A.start} (List.ofFn x ++ [a])) (n-(k+1)) := by
  have he : n-k = n-(k+1)+1 := by omega
  rw [he] at hv
  obtain ⟨b,hb,hv⟩ := completion_step _ _ _ hv
  have hab : a = b := by
    by_contra hn
    exact ha (by simp [fixedFallback,he,hb,hn])
  subst b
  simpa only [Constraint.evalFrom,List.foldl_append] using hv

/-- Every positive-probability prefix admits a completion, also after
switching to the deterministic fallback. -/
theorem generator_viable (A : Constraint Sym Q) (M : HMM Sym h) (p : Kernel Sym)
    (n : ℕ) (hL : (A.lang n).Nonempty) (ε δ : ℝ) {N : ℕ} (hn : 0 < N)
    (v : Fin N → Table Sym n) (hv : ∀ j, v j ∈ (core A M n ε δ).support)
    (k : ℕ) (hk : k ≤ n) (x : Fin k → Sym)
    (hx : (approxGenerator A M n p (fixedFallback A n p) v).law k x ≠ 0) :
    viable A (A.evalFrom {A.start} (List.ofFn x)) (n-k) := by
  induction k with
  | zero =>
    obtain ⟨y,hy⟩ := hL
    have ht := viable_word A {A.start} y hy.2
    rw [hy.1] at ht
    simpa [Constraint.evalFrom] using ht
  | succ k ih =>
    rw [Kernel.law] at hx
    obtain ⟨hprev,ha⟩ := mul_ne_zero_iff.mp hx
    have ht := ih (by omega) (Fin.init x) hprev
    rw [List.ofFn_succ',List.concat_eq_append]
    let y := Fin.init x
    let a := x (Fin.last k)
    change viable A (A.evalFrom {A.start} (List.ofFn y ++ [a])) _
    unfold approxGenerator weighted at ha
    dsimp only at ha
    split at ha
    · have hs : completionProb A M n (List.ofFn y ++ [a]) ≠ 0 := by
        intro hz
        have he := (table_factor A M n ε δ hn v hv k hk y a).2
        rw [hz,zero_mul] at he
        apply ha
        rw [he,mul_zero,zero_div]
      simpa using viable_of_completion A M n _ hs
    · exact fallback_step A p n k hk y a ht ha

/-- The concrete decoder returns only accepted words for every supported
table of coins, even outside the high-probability event in Theorem 2. -/
theorem fixed_acceptance (A : Constraint Sym Q) (M : HMM Sym h) (p : Kernel Sym)
    (n : ℕ) (hL : (A.lang n).Nonempty) (ε δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (v : Fin (thePar (h := h) A n ε δ).nu → Table Sym n)
    (hv : v ∈ (ofFnM (thePar (h := h) A n ε δ).nu fun _ => core A M n ε δ).support)
    (x : Fin n → Sym)
    (hx : (approxGenerator A M n p (fixedFallback A n p) v).law n x ≠ 0) :
    List.ofFn x ∈ A.lang n := by
  let N := (thePar (h := h) A n ε δ).nu
  have hN : 0 < N := Nat.ceil_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((one_lt_div hd.1).mpr hd.2)))
  have ht := generator_viable A M p n hL ε δ hN v
    (fun j => marginal_support hv (fun v => v j)
      (ofFnM_marginal N (fun _ => core A M n ε δ) j)) n le_rfl x hx
  rw [viable,Nat.sub_self,coReach] at ht
  exact ⟨List.length_ofFn,ht⟩

#print axioms fixed_acceptance
end
end NFALM.Analysis
