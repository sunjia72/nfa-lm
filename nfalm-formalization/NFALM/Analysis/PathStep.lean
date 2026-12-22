import NFALM.Analysis.Paths
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def readPath (M : HMM Sym h) (par : Params ℝ) (f : PathMap Sym Q h) (s : Rep Q ℝ Sym h)
    (z : Row par × Atom Sym h) :=
  let a := f z.2
  (scoreAtom M.toHMMParams z.1 a.b (remaining a.d z.2) (s.node a.u a.b)).toReal

def pathProduct (A : Constraint Sym Q) (M : HMM Sym h) (par : Params ℝ)
    (T : Target Q h) (B : Finset (Fin par.nt)) (f : PathMap Sym Q h) (s : Rep Q ℝ Sym h) :=
  blockProduct par B (T.atoms A M) (T.weight M) (fun z => (((f z).d + T.bias : ℕ) : ℝ) * T.price A M par)
    (T.mass A M) (readPath M par f s)

def advanceMap (f : PathMap Sym Q h) (l : ℕ) (q : Q) (b : Option (Fin h))
    (j : Atom Sym h → Branch Sym Q h) : PathMap Sym Q h :=
  fun z => if touched f l q b z then (f z).advance (j z).1 else f z

theorem newValue_bound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (t : Node ℝ Sym h × Bool) (ht : t ∈ (oracleNode A M n par l q s b).support)
    (r : Row par) (j : Branch Sym Q h) (hj : legalBranch A M n l q b j) :
    newValue M par b t (r,j) ≤ branchLimit A M n par l q b j := by
  have hcap := branch_cap A M n par hk l hl q s b hr r j hj t ht
  have hz : 0 < atomWeight M.toHMMParams b (tagged j).2 := by
    simpa [atomWeight,tagged,prependAtom,HMMParams.pathWeight] using
      mul_pos (productive_edge A M n l q b j.1 hj.1).1 hj.2.2
  have hpos := div_nonneg (suffixMass_nonneg A M (n-l) {q} b)
    (mul_nonneg (sub_nonneg.mpr hk.2.le) hz.le)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap).trans_eq (ENNReal.toReal_ofReal hpos)

theorem path_step (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hr : ready A M n par l q s b)
    (hE : (edges A M.toHMMParams n l q b).Nonempty)
    (T : Target Q h) (B : Finset (Fin par.nt)) (f : PathMap Sym Q h)
    (hf : ∀ z ∈ T.atoms A M, OnPath A M n T z (f z))
    (j : Atom Sym h → Branch Sym Q h)
    (hj : ∀ z ∈ T.atoms A M, touched f l q b z →
      remaining (f z).d z = (tagged (j z)).2 ∧ legalBranch A M n l q b (j z)) :
    ex (oracleNode A M n par l q s b) (fun t =>
      pathProduct A M par T B f (writeRow l q b s t.1)) ≤
      pathProduct A M par T B (advanceMap f l q b j) s := by
  let U := T.atoms A M
  let p := touched f l q b
  let g := advanceMap f l q b j
  have hleg (i) (hi : i ∈ (U.filter p).image j) : legalBranch A M n l q b i := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact (hj z h1 h2).2
  have hd : 0 ≤ T.price A M par :=
    div_nonneg (suffixMass_nonneg A M _ _ _) (sub_nonneg.mpr hk.2.le)
  apply block_step _ (finite_node A M n par l q s b) par B U p j (T.weight M)
    (fun z => (((f z).d + T.bias : ℕ) : ℝ) * T.price A M par) (fun z => (((g z).d + T.bias : ℕ) : ℝ) * T.price A M par)
    (T.mass A M) (T.price A M par) (readPath M par f s) (readPath M par g s)
    (fun t => readPath M par f (writeRow l q b s t.1)) (newValue M par b)
    (previousValue M par s) (branchLimit A M n par l q b)
  · exact fun z _ => pathWeight_nonneg M T.b z.1 z.2
  · exact fun z _ => mul_nonneg (Nat.cast_nonneg _) hd
  · exact fun _ => ENNReal.toReal_nonneg
  · intro r z hz
    by_cases h : p z
    · have hs := (split_cons _ _ _ (hj z hz h).1).1
      change touched f l q b z at h
      simp [g,p,readPath,advanceMap,h,Position.advance,hs,previousValue,oldHit,childNode]
    · change ¬ touched f l q b z at h
      simp [readPath,g,advanceMap,h,p]
  · intro t ht r z hz
    by_cases h : p z
    · have hs := (hj z hz h).1
      obtain ⟨hu,hb⟩ := h
      simp [readPath,p,touched,writeRow,hu,hb,hs,newValue,branchHit]
    · change ¬ ((f z).u = .mid l q ∧ (f z).b = b) at h
      simp only [readPath,writeRow,p,touched,ite_eq_right h]
  · intro z hz
    unfold g advanceMap
    by_cases h : p z <;> simp [p] at h ⊢ <;> simp [h, Position.advance,add_mul]; ring
  · exact path_cost A M n par hk.2 l q b T f hf j (fun z hz ht => (hj z hz ht).1)
  · exact fun t ht r i hi => ⟨ENNReal.toReal_nonneg,
      newValue_bound A M n par hk l hl q s b hr t ht r i (hleg i hi)⟩
  · exact fun _ => ENNReal.toReal_nonneg
  · exact fun F hF => coordinate_prod A M n par hk l hl q s b hr hE F
      (fun i hi => hleg i.2 (hF i hi))

#print axioms path_step
end
end NFALM.Analysis
