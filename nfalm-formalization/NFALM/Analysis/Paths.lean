import NFALM.Analysis.Splicing
import NFALM.Analysis.BlockStep
import NFALM.Analysis.NodeMixed
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section

structure Target (Q : Type) (h : ℕ) where
  k : ℕ
  R : Finset Q
  b : Option (Fin h)
  bias : ℕ := 0

structure Position (Q : Type) (h : ℕ) where
  d : ℕ
  u : UState Q
  b : Option (Fin h)

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}
abbrev PathMap (Sym Q : Type) (h : ℕ) := Atom Sym h → Position Q h
abbrev Available (Q : Type) (h : ℕ) := UState Q → Option (Fin h) → Prop

def Target.atoms (T : Target Q h) (A : Constraint Sym Q) (M : HMM Sym h) :=
  words A M T.k T.R T.b

def Target.mass (T : Target Q h) (A : Constraint Sym Q) (M : HMM Sym h) :=
  suffixMass A M T.k T.R T.b

def Target.price (T : Target Q h) (A : Constraint Sym Q) (M : HMM Sym h) (par : Params ℝ) :=
  T.mass A M / (1-par.kappa)

def Target.weight (T : Target Q h) (M : HMM Sym h) := atomWeight M.toHMMParams T.b

def OnPath (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (T : Target Q h)
    (z : Atom Sym h) (f : Position Q h) : Prop :=
  CanonicalAtom A M n f.u f.b (remaining f.d z) ∧
  afterLabel T.b (before f.d z).2 = f.b ∧
  match f.u with
  | .final => f.d = T.k
  | .mid l q => f.d + (n-l) = T.k ∧ q ∈ A.evalFrom T.R (before f.d z).1

def ValidPaths (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (T : Target Q h)
    (D : Available Q h) (f : PathMap Sym Q h) :=
  ∀ z ∈ T.atoms A M, OnPath A M n T z (f z) ∧ D (f z).u (f z).b

def Position.advance (f : Position Q h) (e : Edge Sym Q h) : Position Q h :=
  ⟨f.d+1,e.2.1,some e.2.2⟩

omit [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] in
theorem split_cons (d : ℕ) (z : Atom Sym h) (j : Branch Sym Q h)
    (hj : remaining d z = (tagged j).2) :
    remaining (d+1) z = j.2 ∧
    before (d+1) z = joinAtom (before d z) ([j.1.1],[j.1.2.2]) := by
  have aux {α : Type} (x : List α) (a : α) (y : List α) (h : x.drop d = a :: y) :
      x.drop (d+1) = y ∧ x.take (d+1) = x.take d ++ [a] := by
    constructor
    · rw [← List.drop_drop,h]; rfl
    · have hh := congrArg List.head? h
      rw [List.head?_drop] at hh
      simp [List.take_add_one,hh]
  obtain ⟨h1,h2⟩ := Prod.mk.inj hj
  obtain ⟨hx,ht⟩ := aux z.1 _ _ h1
  obtain ⟨hy,hu⟩ := aux z.2 _ _ h2
  exact ⟨Prod.ext hx hy,Prod.ext ht hu⟩

theorem path_branch (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (T : Target Q h) (z : Atom Sym h) (f : Position Q h)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (hu : f.u = .mid l q) (hb : f.b = b)
    (hf : OnPath A M n T z f) :
    ∃ j : Branch Sym Q h, remaining f.d z = (tagged j).2 ∧
      legalBranch A M n l q b j ∧ OnPath A M n T z (f.advance j.1) := by
  obtain ⟨hc,hlabel,hr⟩ := hf
  rw [hu] at hr
  rw [hu,hb] at hc
  generalize he : remaining f.d z = y at hc
  cases hc with
  | step _ _ _ e a hE hfirst ha =>
    refine ⟨(e,a),rfl,⟨hE,hfirst,ha.positive⟩,?_⟩
    obtain ⟨hs,ht⟩ := split_cons f.d z (e,a) he
    unfold OnPath Position.advance
    dsimp only
    rw [hs,ht]
    refine ⟨ha,by simp [joinAtom,afterLabel],?_⟩
    obtain ⟨hd,hq⟩ := hr
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hE
    obtain ⟨v,hv,hc⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
    unfold Program.succ at hv
    split at hv
    · rename_i hlt
      obtain ⟨t,hstep,rfl⟩ := Finset.mem_image.mp hv
      refine ⟨by omega,?_⟩
      simp only [joinAtom,Constraint.evalFrom,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact Finset.mem_biUnion.mpr ⟨q,hq,hstep⟩
    · split at hv
      · rename_i hx
        simp only [Finset.mem_singleton] at hv
        subst v
        dsimp only
        omega
      · simp at hv

def touched (f : PathMap Sym Q h) (l : ℕ) (q : Q) (b : Option (Fin h)) (z : Atom Sym h) :=
  (f z).u = .mid l q ∧ (f z).b = b

def branchLimit (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (b : Option (Fin h)) (j : Branch Sym Q h) :=
  suffixMass A M (n-l) {q} b / ((1-par.kappa) * atomWeight M.toHMMParams b (tagged j).2)

theorem path_cost (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa < 1) (l : ℕ) (q : Q) (b : Option (Fin h))
    (T : Target Q h) (f : PathMap Sym Q h)
    (hf : ∀ z ∈ T.atoms A M, OnPath A M n T z (f z))
    (j : Atom Sym h → Branch Sym Q h)
    (hj : ∀ z ∈ T.atoms A M, touched f l q b z → remaining (f z).d z = (tagged (j z)).2)
    (i : Branch Sym Q h) (hi : i ∈ ((T.atoms A M).filter (touched f l q b)).image j) :
    pushWeight ((T.atoms A M).filter (touched f l q b)) j (T.weight M) i *
      branchLimit A M n par l q b i ≤ T.price A M par := by
  let F := ((T.atoms A M).filter (touched f l q b)).filter fun z => j z = i
  have aux (z) (hz : z ∈ F) :
      (f z).d + (n-l) = T.k ∧ remaining (f z).d z = (tagged i).2 ∧
      q ∈ A.evalFrom T.R (before (f z).d z).1 ∧ afterLabel T.b (before (f z).d z).2 = b ∧
      0 < atomWeight M.toHMMParams b (tagged i).2 := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hm
    have hs := hj z hu ht
    rw [he] at hs
    obtain ⟨hc,ha,hr⟩ := hf z hu
    rw [ht.1] at hr
    rw [ht.2,hs] at hc
    exact ⟨hr.1,hs,hr.2,ha.trans ht.2,hc.positive⟩
  obtain ⟨z,hz,hji⟩ := Finset.mem_image.mp hi
  have hbase := aux z (Finset.mem_filter.mpr ⟨hz,hji⟩)
  have he := collision_cost A M T.R q T.b b (f z).d (n-l) F (tagged i).2 hbase.2.2.2.2
    (by
      intro a ha
      obtain ⟨hd,hs,hq,hb,_⟩ := aux a ha
      have hd' : (f z).d = (f a).d := Nat.add_right_cancel (hbase.1.trans hd.symm)
      rw [hbase.1,hd']
      exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,hs,hq,hb⟩) par.kappa hk
  rw [hbase.1] at he
  unfold pushWeight
  convert he using 6 <;> rfl

#print axioms path_branch
#print axioms path_cost
end
end NFALM.Analysis
