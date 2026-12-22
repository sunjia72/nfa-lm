import NFALM.Analysis.PathStep
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def momentBudget (par : Params ℝ) (n : ℕ) (W : ℝ) (m : ℕ) :=
  ENNReal.ofReal ((par.ns : ℝ) * (n+1 : ℝ) * W^2 / (1-par.kappa)) ^ m

def PathBound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (D : Available Q h) (P : PMF (Rep Q ℝ Sym h)) : Prop :=
  ∀ T : Target Q h, T.k + T.bias ≤ n+1 → ∀ (B : Finset (Fin par.nt)) (f : PathMap Sym Q h),
    ValidPaths A M n T D f →
      ex P (pathProduct A M par T B f) ≤ momentBudget par n (T.mass A M) B.card

def baseAvailable (Q : Type) (h : ℕ) : Available Q h := fun u _ => u = .final

theorem path_init (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa < 1) : PathBound A M n par (baseAvailable Q h) (PMF.pure Rep.init) := by
  intro T hn B f hf
  let U := T.atoms A M
  have terminal (z) (hz : z ∈ U) :
      (f z).d = T.k ∧ (∀ r : Row par, readPath M par f Rep.init (r,z) = 1) := by
    obtain ⟨⟨hc,_,hd⟩,hu⟩ := hf z hz
    change (f z).u = .final at hu
    rw [hu] at hd hc
    refine ⟨hd,?_⟩
    intro r
    simp only [readPath,hu]
    generalize (f z).b = b at hc ⊢
    generalize remaining (f z).d z = a at hc ⊢
    cases hc
    simp [Rep.init,Node.terminal,scoreAtom,normalizedHit,atomWeight,HMMParams.pathWeight]
  have hsum (b : Fin par.nt) : ∑ z ∈ rows par b ×ˢ U, T.weight M z.2 *
      readPath M par f Rep.init z = (par.ns : ℝ) * T.mass A M := by
    rw [Finset.sum_product]
    have h1 (r : Row par) : ∑ z ∈ U, T.weight M z * readPath M par f Rep.init (r,z) =
        T.mass A M := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (words_mass A M T.k T.R T.b)
      intro z hz
      rw [(terminal z hz).2,mul_one]
      rfl
    simp_rw [h1]
    simp [rows_card]
  let d := ((T.k + T.bias : ℕ) : ℝ) * T.price A M par
  have he (b : Fin par.nt) :
      potential (rows par b ×ˢ U) (fun z => T.weight M z.2)
        (fun z => (((f z.2).d + T.bias : ℕ) : ℝ) * T.price A M par)
        (par.ns * T.mass A M) (readPath M par f Rep.init) = d * (par.ns * T.mass A M) := by
    rw [potential,hsum,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,← hsum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(terminal z.2 (Finset.mem_product.mp hz).2).1,mul_assoc]
  rw [ex_pure,pathProduct,blockProduct]
  change ENNReal.ofReal (∏ b ∈ B, potential (rows par b ×ˢ U) _ _ _ _) ≤ _
  simp_rw [he]
  have hw : 0 ≤ T.mass A M := suffixMass_nonneg A M _ _ _
  have hk' := sub_pos.mpr hk
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hw hk'.le)
  rw [Finset.prod_const, ENNReal.ofReal_pow (by positivity)]
  apply pow_le_pow_left₀ zero_le
  apply ENNReal.ofReal_le_ofReal
  have h' : ((T.k + T.bias : ℕ) : ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hn
  unfold d Target.price
  calc
    _ = ((T.k + T.bias : ℕ) : ℝ) * (par.ns * (T.mass A M)^2 / (1-par.kappa)) := by ring
    _ ≤ ((n:ℝ)+1) * (par.ns * (T.mass A M)^2 / (1-par.kappa)) := by gcongr
    _ = _ := by ring

def addAvailable (D : Available Q h) (l : ℕ) (q : Q) (b : Option (Fin h)) : Available Q h :=
  fun u c => D u c ∨ (u = .mid l q ∧ c = b)

def drawNode (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h) :=
  (oracleNode A M n par l q s b).map fun d => writeRow l q b s d.1

theorem path_unaffected (A : Constraint Sym Q) (M : HMM Sym h) (par : Params ℝ)
    (T : Target Q h) (B : Finset (Fin par.nt)) (f : PathMap Sym Q h)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h) (d : Node ℝ Sym h)
    (hn : ∀ z ∈ T.atoms A M, ¬ touched f l q b z) :
    pathProduct A M par T B f (writeRow l q b s d) = pathProduct A M par T B f s := by
  have he (z : Row par × Atom Sym h) (hz : z.2 ∈ T.atoms A M) :
      readPath M par f (writeRow l q b s d) z = readPath M par f s z := by
    have ht := hn z.2 hz
    unfold touched at ht
    simp only [readPath,writeRow,ite_eq_right ht]
  unfold pathProduct blockProduct
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold potential
  have aux (w : Row par × Atom Sym h → ℝ) :
      ∑ z ∈ rows par t ×ˢ T.atoms A M, w z * readPath M par f (writeRow l q b s d) z =
      ∑ z ∈ rows par t ×ˢ T.atoms A M, w z * readPath M par f s z := by
    exact Finset.sum_congr rfl fun z hz => by rw [he z (Finset.mem_product.mp hz).2]
  rw [aux,aux]

theorem path_update (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ico (0:ℝ) 1) (l : ℕ) (hl : l < n) (q : Q)
    (b : Option (Fin h)) (P : PMF (Rep Q ℝ Sym h)) (D : Available Q h)
    (hr : ∀ s ∈ P.support, ready A M n par l q s b)
    (hc : ∀ e ∈ edges A M.toHMMParams n l q b, D e.2.1 (some e.2.2))
    (hp : PathBound A M n par D P) :
    PathBound A M n par (addAvailable D l q b) (P.bind (drawNode A M n par l q b)) := by
  intro T hn B f hf
  rw [ex_bind]
  by_cases ha : ∃ z ∈ T.atoms A M, touched f l q b z
  case neg =>
    push Not at ha
    refine le_trans (ex_le_support _ ?_) (hp T hn B f (fun z hz =>
      ⟨(hf z hz).1,(hf z hz).2.resolve_right (ha z hz)⟩))
    intro s _
    rw [drawNode,ex_map]
    exact (ex_fixed _ _ _ fun t _ => path_unaffected A M par T B f l q b s t.1 ha).le
  have hstep (z) (hz : z ∈ T.atoms A M) (ht : touched f l q b z) :=
    path_branch A M n T z (f z) l q b ht.1 ht.2 (hf z hz).1
  obtain ⟨z,hz,ht⟩ := ha
  obtain ⟨j0,_,hleg,_⟩ := hstep z hz ht
  have hE : (edges A M.toHMMParams n l q b).Nonempty := ⟨_,hleg.1⟩
  let : Nonempty (Branch Sym Q h) := ⟨j0⟩
  choose! j hj using hstep
  let g := advanceMap f l q b j
  have hg : ValidPaths A M n T D g := by
    intro a ha
    unfold g advanceMap
    split
    · rename_i h
      exact ⟨(hj a ha h).2.2,hc _ (hj a ha h).2.1.1⟩
    · rename_i h
      exact ⟨(hf a ha).1,(hf a ha).2.resolve_right h⟩
  refine le_trans (ex_le_support _ ?_) (hp T hn B g hg)
  intro s hs
  rw [drawNode,ex_map]
  exact path_step A M n par hk l hl q s b (hr s hs) hE T B f (fun a h => (hf a h).1)
    j (fun a h ht => ⟨(hj a h ht).1,(hj a h ht).2.1⟩)

#print axioms path_update
end
end NFALM.Analysis
