import NFALM.Analysis.ScheduleTransfer
import NFALM.Analysis.Query
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section

theorem row_support {α : Type} (k : ℕ) (f : ℕ → PMF α) (d : α)
    (T : List α) (ht : T ∈ ((List.range k).mapM f).support) (i : Fin k) :
    T.getD i.val d ∈ (f i.val).support := by
  have he : List.range k = List.ofFn (fun i : Fin k => i.val) := by
    apply List.ext_getElem <;> simp
  rw [he,mapM_ofFn_pmf,map_eq_bind,PMF.mem_support_bind_iff] at ht
  obtain ⟨v,hv,ht⟩ := ht
  simp only [PMF.support_pure,Set.mem_singleton_iff] at ht
  subst T
  simp only [List.getD,List.getElem?_ofFn,i.isLt,dite_true,Fin.eta,Option.getD_some]
  have hm : v i ∈ ((ofFnM k fun j => f j.val).map fun z => z i).support := by
    rw [map_eq_bind,PMF.mem_support_bind_iff]
    exact ⟨v,hv,by simp⟩
  rwa [ofFnM_marginal] at hm

variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

def soundRows (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) : Prop :=
  ∀ u b (i : Fin (par.ns * par.nt)), ∀ z ∈ (s.node u b).S i.val, CanonicalAtom A M n u b z

theorem sound_node (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) (hs : soundRows A M n par s)
    (d : Node ℝ Sym h × Bool) (hd : d ∈ (oracleNode A M n par l q s b).support) :
    soundRows A M n par (writeRow l q b s d.1) := by
  intro u c i z hz
  simp only [writeRow] at hz
  split at hz
  case isFalse => exact hs u c i z hz
  rename_i he
  obtain ⟨rfl,rfl⟩ := he
  unfold oracleNode at hd
  split at hd
  case isFalse =>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst d
    exact hs _ _ i z hz
  rw [PMF.mem_support_bind_iff] at hd
  obtain ⟨T,ht,hd⟩ := hd
  rw [map_eq_bind,PMF.mem_support_bind_iff] at hd
  obtain ⟨v,hv,hd⟩ := hd
  simp only [PMF.support_pure,Set.mem_singleton_iff] at hd
  subst d
  rw [finishNode,pmf_bind_eq,PMF.mem_support_bind_iff] at hv
  obtain ⟨S,hS,hv⟩ := hv
  rw [pmf_pure_eq,PMF.support_pure,Set.mem_singleton_iff] at hv
  subst v
  have hzT : z ∈ T.getD i.val ∅ := reduce_support _ _ (row_support _ _ ∅ S hS i) hz
  unfold expand at ht
  have hrow := row_support _ _ ∅ T ht i
  simp only [pmf_bind_eq,pmf_pure_eq,PMF.mem_support_bind_iff,PMF.support_pure,
    Set.mem_singleton_iff] at hrow
  obtain ⟨kept,hk,he⟩ := hrow
  rw [he] at hzT
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hzT
  obtain ⟨hj,hfirst⟩ := Finset.mem_filter.mp hj
  obtain ⟨e,he,he'⟩ := Finset.mem_biUnion.mp (reduce_support _ _ hk hj)
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he'
  exact CanonicalAtom.step _ _ _ e a he hfirst (hs _ _ i a ha)

theorem sound_labels (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (bs : List (Option (Fin h))) (s : Rep Q ℝ Sym h)
    (hs : soundRows A M n par s) (t : Rep Q ℝ Sym h × Bool)
    (ht : t ∈ (oracleLabels A M n par l q bs s).support) : soundRows A M n par t.1 := by
  induction bs generalizing s t with
  | nil => simp [oracleLabels,pass] at ht; subst t; exact hs
  | cons b bs ih =>
    rw [oracleLabels] at ht
    obtain ⟨d,hd,v,hv,rfl⟩ := chain_support ht
    exact ih _ (sound_node A M n par l q s b hs d hd) v hv

theorem sound_run (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (hs : soundRows A M n par s) (t : CorrectedOutcome Q Sym h)
    (ht : t ∈ (oracleRun A M n par todo s).support) : soundRows A M n par t.1.1 := by
  induction todo generalizing s t with
  | nil => simp [oracleRun,pass] at ht; subst t; exact hs
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [oracleRun] at ht
    obtain ⟨d,hd,v,hv,rfl⟩ := chain_support ht
    obtain ⟨a,ha,y,hy,rfl⟩ := chain_support hv
    simp [pass] at hy
    subst y
    exact ih _ (sound_labels A M n par l q _ s hs d hd) a ha

theorem oracle_sound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (t : CorrectedOutcome Q Sym h) (ht : t ∈ (oracle A M n par).support) :
    soundRows A M n par t.1.1 := by
  refine sound_run A M n par _ Rep.init ?_ t ht
  intro u b i z hz
  cases u <;> cases b <;> simp [Rep.init,Node.default,Node.terminal] at hz
  subst z
  exact .terminal _

open Interface
theorem CanonicalAtom.accepted {A : Constraint Sym Q} {M : HMM Sym h} {n : ℕ}
    {u : UState Q} {b : Option (Fin h)} {z : Atom Sym h}
    (ha : CanonicalAtom A M n u b z) :
    accepts A n u z.1 = true ∧ z.2.length = z.1.length := by
  induction ha with
  | terminal => simp [accepts]
  | step l q b e z he hf hz ih =>
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
    obtain ⟨v,hv,hc⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
    refine ⟨?_,by simp [prependAtom,ih.2]⟩
    unfold Program.succ at hv
    split at hv
    · rename_i hl
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
      have hm := ih.1
      simp [accepts,cacheRow_correct] at hm
      simp only [prependAtom,accepts,decide_eq_true_eq,List.length_cons,cacheRow_correct,
        cacheRow,extendRow]
      exact ⟨by omega,by omega,q,by simp,⟨t,ht,hm.2.2⟩⟩
    · split at hv
      · rename_i hl
        simp only [Finset.mem_singleton] at hv
        subst v
        have hm := ih.1
        simp [accepts] at hm
        simp [prependAtom, accepts, hm,Constraint.evalFrom,hl.1,hl.2]
        omega
      · simp at hv

def atomSet (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ) (q : Q)
    (b : Option (Fin h)) : Finset (Atom Sym h) :=
  (Finset.univ.image (fun x : (Fin (n-l) → Sym) × (Fin (n-l) → Fin h) =>
    (List.ofFn x.1,List.ofFn x.2))).filter (CanonicalAtom A M n (.mid l q) b)

theorem atomSet_mem (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ) (q : Q)
    (b : Option (Fin h)) (z : Atom Sym h) :
    z ∈ atomSet A M n l q b ↔ CanonicalAtom A M n (.mid l q) b z := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun hz => Finset.mem_filter.mpr ⟨?_,hz⟩⟩
  obtain ⟨hx,hy⟩ := hz.accepted
  simp [accepts] at hx
  have rep {α : Type} (x : List α) (h : x.length = n-l) : ∃ f : Fin (n-l) → α, List.ofFn f = x := by
    rw [← h]
    exact ⟨x.get,List.ofFn_get x⟩
  obtain ⟨x,hx⟩ := rep z.1 (by omega)
  obtain ⟨y,hy⟩ := rep z.2 (by omega)
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,Prod.ext hx hy⟩

theorem atomSet_mass (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ) (q : Q)
    (b : Option (Fin h)) :
    ∑ z ∈ atomSet A M n l q b, atomWeight M.toHMMParams b z ≤ suffixMass A M (n-l) {q} b := by
  let f := fun x : (Fin (n-l) → Sym) × (Fin (n-l) → Fin h) => (List.ofFn x.1,List.ofFn x.2)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨w,v⟩ he
    simpa [f,List.ofFn_injective.eq_iff] using he
  rw [atomSet,Finset.sum_filter,Finset.sum_image hi.injOn,Fintype.sum_prod_type,suffixMass]
  refine Finset.sum_le_sum fun x _ => ?_
  have he : tailW M.toHMMParams b (List.ofFn x) =
      ∑ y : Fin (n-l) → Fin h, atomWeight M.toHMMParams b (List.ofFn x,List.ofFn y) := by
    have aux (w : List Sym) (k : ℕ) (h : w.length = k) : tailW M.toHMMParams b w =
        ∑ y : Fin k → Fin _, atomWeight M.toHMMParams b (w,List.ofFn y) := by subst k; rfl
    exact aux _ _ (List.length_ofFn)
  rw [he]
  split
  · exact Finset.sum_le_sum fun y _ => by
      split
      · exact le_rfl
      · exact pathWeight_nonneg M _ _ _
  · rename_i hn
    exact le_of_eq (Finset.sum_eq_zero fun y _ => by
      apply ite_eq_right
      intro hz
      have hx := hz.accepted.1
      exact hn (of_decide_eq_true hx).2.2)

#print axioms oracle_sound
#print axioms atomSet_mass
end
end NFALM.Analysis
