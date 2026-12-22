import NFALM.Analysis.Frozen

/-! Reveal just the queries made by the decoder. Conditional on a fixed
precomputation the random table has independent coordinates. A decoder
only visits a parent of a given length once, so fresh draws have the
same distribution as reading those coordinates. -/
namespace NFALM.PaperAudit
open Analysis Program
open scoped Classical
noncomputable section

/-- Replace a single table entry by a fresh draw, leaving everything
observed by the continuation unchanged. -/
theorem reveal_one {α β : Type} (m : ℕ) (p : Fin m → PMF α) (i : Fin m)
    (F : α → (Fin m → α) → PMF β)
    (h : ∀ a v w, (∀ j, j ≠ i → v j = w j) → F a v = F a w) :
    (ofFnM m p).bind (fun v => F (v i) v) =
      (p i).bind (fun a => (ofFnM m p).bind (F a)) := by
  let c := fun j (a b : α) => if j = i then b else a
  have hf : (fun j => (p j).bind (fun a => (p j).map (c j a))) = p := by
    funext j
    by_cases hj : j = i
    · simp only [c,hj,ite_true]
      rw [PMF.bind_const]
      exact PMF.map_id _
    · simp only [c,hj,ite_false]
      refine Eq.trans ?_ (PMF.bind_pure (p j))
      congr 1
      funext a
      exact PMF.map_const _ _
  have hz := ofFnM_zip m p p c
  rw [hf] at hz
  conv_lhs => rw [hz,PMF.bind_bind]
  conv_rhs => rw [← ofFnM_marginal m p i,PMF.bind_map]
  simp only [PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm]
  congr 1
  funext w
  congr 1
  funext v
  simp only [c,ite_true]
  apply h
  intro j hj
  simp [hj]

variable {Sym Q : Type} [LinearOrder Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem reveal_address {β : Type} (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (s : PreState Q ℝ Sym h) (i : Address Sym n)
    (F : ℝ → Table Sym n → PMF β)
    (hF : ∀ a t u, (∀ j, j ≠ i → t j = u j) → F a t = F a u) :
    (allQueries A M n s).bind (fun t => F (t i) t) =
      (compute pmfRandom A M.toHMMParams n s (asWord i)).bind
        (fun a => (allQueries A M n s).bind (F a)) := by
  let e := Fintype.equivFin (Address Sym n)
  let p := fun j => compute pmfRandom A M.toHMMParams n s (asWord (e.symm j))
  have hr := reveal_one _ p (e i) (fun a v => F a (v ∘ e)) (by
    intro a v w h
    apply hF
    intro j hj
    exact h (e j) (fun he => hj (e.injective he)))
  have he : p (e i) = compute pmfRandom A M.toHMMParams n s (asWord i) := by simp [p]
  rw [he] at hr
  simp only [allQueries,PMF.bind_map,Function.comp_def]
  exact hr

theorem reveal_candidates {β : Type} (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (s : PreState Q ℝ Sym h) (ix : Sym → Address Sym n)
    (hi : Function.Injective ix) (syms : List Sym) (hn : syms.Nodup)
    (F : List (Sym × ℝ) → Table Sym n → PMF β)
    (hF : ∀ es t u, (∀ j, (∀ a ∈ syms, j ≠ ix a) → t j = u j) → F es t = F es u) :
    (allQueries A M n s).bind (fun t => F (syms.map fun a => (a,t (ix a))) t) =
      (syms.mapM fun a => do
        let z ← compute pmfRandom A M.toHMMParams n s (asWord (ix a))
        pure (a,z)).bind (fun es => (allQueries A M n s).bind (F es)) := by
  induction syms generalizing F with
  | nil => simp [pmf_pure_eq]
  | cons a syms ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hn
    let G := fun z (t : Table Sym n) => F ((a,z)::syms.map (fun b => (b,t (ix b)))) t
    have hg : ∀ z t u, (∀ j, j ≠ ix a → t j = u j) → G z t = G z u := by
      intro z t u ht
      have he : syms.map (fun b => (b,t (ix b))) = syms.map (fun b => (b,u (ix b))) := by
        apply List.map_congr_left
        intro b hb
        rw [ht (ix b) (fun hx => hna ((hi hx) ▸ hb))]
      unfold G
      rw [he]
      exact hF _ _ _ fun j hj => ht _ (hj a (by simp))
    refine (reveal_address A M n s (ix a) G hg).trans ?_
    simp only [List.mapM_cons,pmf_bind_eq,pmf_pure_eq,PMF.bind_bind,PMF.pure_bind]
    congr 1
    funext z
    refine ih hnd (fun es => F ((a,z)::es)) ?_
    intro es t u ht
    exact hF _ _ _ fun j hj => ht j (fun b hb => hj b (List.mem_cons_of_mem _ hb))

variable [Fintype Q]

/-- Once the next token has been chosen, queries at all shorter
parent lengths are unobservable, regardless of the token draw law. -/
theorem frozenLoop_suffix (A : Constraint Sym Q) (n : ℕ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ)
    (t u : Table Sym n) (k : ℕ) (x : List Sym)
    (he : ∀ i, x.length ≤ i.1.val → t i = u i) :
    frozenLoop A n t draw lm k x = frozenLoop A n u draw lm k x := by
  induction k generalizing x with
  | zero => simp [frozenLoop]
  | succ k ih =>
    have hs : lookupScores t x.length x.get = lookupScores u x.length x.get := by
      funext a
      unfold lookupScores
      split
      · exact he _ le_rfl
      · rfl
    rw [frozenLoop,frozenLoop,hs]
    dsimp only
    split
    · rfl
    congr 1
    funext a
    exact ih _ (fun i hi => he i (le_trans (by simp) hi))

omit [Fintype Sym] in
theorem candidate_lookup (syms : List Sym) (f : Sym → ℝ) (a : Sym) (ha : a ∈ syms) :
    (syms.map (fun b => (b,f b))).lookup a = some (f a) := by
  induction syms with
  | nil => contradiction
  | cons b syms ih =>
    by_cases hab : a = b
    · subst b
      simp
    · rw [List.map_cons,List.lookup_cons, show (a == b) = false from beq_eq_false_iff_ne.mpr hab]
      exact ih ((List.mem_cons.mp ha).resolve_left hab)

/-- Conditional on the entire state, evaluating all queries before
decoding gives the same word law as the adaptive generation loop. -/
theorem allQueries_loop (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (s : PreState Q ℝ Sym h) (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ)
    (k : ℕ) (x : List Sym) (hx : x.length + k = n) :
    (allQueries A M n s).bind (fun t => frozenLoop A n t draw lm k x) =
      generate.loop pmfRandom draw A M.toHMMParams n lm s (Finset.univ.sort (· ≤ ·)) k x := by
  let syms := (Finset.univ : Finset Sym).sort (· ≤ ·)
  induction k generalizing x with
  | zero => simp [frozenLoop,generate.loop,PMF.bind_const,pmf_pure_eq]
  | succ k ih =>
    have hk : x.length < n := by omega
    let ix := fun a : Sym => (⟨⟨x.length,hk⟩,x.get,a⟩ : Address Sym n)
    have hi : Function.Injective ix := by
      intro a b he
      exact congrArg (fun j : Address Sym n => j.2.2) he
    have hword (a : Sym) : asWord (ix a) = x ++ [a] := by simp [ix,asWord]
    let F := fun (es : List (Sym × ℝ)) (t : Table Sym n) =>
      let w := fun a => lm x a * (es.lookup a).getD 0
      if (syms.map w).sum = 0 then PMF.pure (x ++ completion A (n-x.length) (A.evalFrom {A.start} x))
      else (draw w).bind fun a => frozenLoop A n t draw lm k (x ++ [a])
    have hF : ∀ es t u, (∀ j, (∀ a ∈ syms, j ≠ ix a) → t j = u j) → F es t = F es u := by
      intro es t u htu
      unfold F
      dsimp only
      split
      · rfl
      congr 1
      funext a
      apply frozenLoop_suffix
      intro i hi
      apply htu
      intro b _ he
      subst i
      simp [ix] at hi
    have he (t : Table Sym n) :
        frozenLoop A n t draw lm (k+1) x = F (syms.map fun a => (a, t (ix a))) t := by
      have hw : (fun a => lm x a *
          ((syms.map fun b => (b,t (ix b))).lookup a).getD 0) =
          (fun a => lm x a * lookupScores t x.length x.get a) := by
        funext a
        rw [candidate_lookup syms (fun b => t (ix b)) a (by simp [syms])]
        simp [lookupScores,hk,ix]
      rw [frozenLoop]
      unfold F
      dsimp only
      rw [hw,← List.sum_toFinset _ (show syms.Nodup from Finset.sort_nodup _ _)]
      simp only [syms,Finset.sort_toFinset]
    rw [funext he,reveal_candidates A M n s ix hi syms (Finset.sort_nodup _ _) F hF]
    rw [generate.loop]
    simp only [hword,pmf_bind_eq,pmf_pure_eq]
    congr 1
    funext es
    unfold F
    dsimp only
    split
    · rw [PMF.bind_const]
    · rw [PMF.bind_comm]
      congr 1
      funext a
      apply ih
      simp
      omega

/-- The random table and the on-demand decoder have the same output
law after averaging over the precomputation and all estimator coins. -/
theorem programScores_generate (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) :
    (programScores A M n ε δ).bind (fun t => frozenLoop A n t draw lm n []) =
      generate pmfRandom draw Real.log A M.toHMMParams n ε δ lm := by
  rw [programScores,PMF.bind_bind,generate,pmf_bind_eq]
  congr 1
  funext s
  exact allQueries_loop A M n s draw lm n [] (by simp)

#print axioms programScores_generate
end
end NFALM.PaperAudit
