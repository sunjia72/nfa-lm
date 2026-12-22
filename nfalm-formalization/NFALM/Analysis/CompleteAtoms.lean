import NFALM.Analysis.SampleSupport

namespace NFALM.Analysis
open Program Interface
open scoped Classical
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

theorem CanonicalAtom.productive {A : Constraint Sym Q} {M : HMM Sym h} {n : ℕ}
    {u : UState Q} {b : Option (Fin h)} {z : Atom Sym h}
    (ha : CanonicalAtom A M n u b z) :
    productiveAux A M.toHMMParams n z.1.length u b = true := by
  have hac := ha.accepted.1
  cases ha with
  | terminal => rfl
  | step l q b e z he _ _ =>
    simp only [accepts,decide_eq_true_eq] at hac
    apply (productive_iff_mass A M _ l n hac.2.1 (by simp [prependAtom]) q b).mpr
    rw [show (prependAtom e z).1.length = n-l by omega]
    exact (edges_iff_mass A M n l hac.1 q b).mp ⟨e,he⟩

theorem cached_exists (R : Finset Q) (f : Q → Bool) (h : ∃ q ∈ R, f q = true) :
    ∃ q ∈ R, f q = true ∧ cachedFirst R f = some q := by
  obtain ⟨q,hq,hf⟩ := h
  let B := R.filter fun t => f t = true
  have hb : B.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨hq,hf⟩⟩
  obtain ⟨ht,hft⟩ := Finset.mem_filter.mp (B.min'_mem hb)
  exact ⟨_,ht,hft,by unfold cachedFirst; rw [dite_eq_left hb]⟩

theorem canonical_complete (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (q : Q) (b : Option (Fin h)) (x : List Sym) (y : List (Fin h))
    (ha : accepts A n (.mid l q) x = true) (hw : 0 < M.pathWeight b x y) :
    CanonicalAtom A M n (.mid l q) b (x,y) := by
  induction x generalizing l q b y with
  | nil =>
    simp [accepts] at ha
    omega
  | cons a x ih =>
    cases y with
    | nil => simp [HMMParams.pathWeight] at hw
    | cons c y =>
      rw [HMMParams.pathWeight] at hw
      have hc := pos_of_mul_pos_left hw (pathWeight_nonneg M _ _ _)
      have hz := pos_of_mul_pos_right hw (psi_nonneg M _ _ _)
      simp [accepts,cacheRow_correct,cacheRow,extendRow] at ha
      obtain ⟨hl,hlen,hacc⟩ := ha
      by_cases hlt : l+1 < n
      · obtain ⟨t,ht,hf,hfirst⟩ := cached_exists _ _ hacc
        have hn : l+1+x.length = n := by omega
        have hi := ih (l+1) t (some c) y ((cached_accepts A n (l+1) t x hlt hn).trans hf) hz
        refine CanonicalAtom.step l q b (a,.mid (l+1) t,c) (x,y) ?_ ?_ hi
        · refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_biUnion.mpr
            ⟨.mid (l+1) t,by simp [Program.succ,hlt,ht],Finset.mem_image.mpr
              ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,?_⟩,rfl⟩⟩⟩
          rw [show n-(l+1) = x.length by omega]
          exact hi.productive
        · simp [cached_firstSucc A n l q a x hlt hn,hfirst]
      · have he : l+1 = n := by omega
        have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
        subst x
        cases y with
        | cons => simp [HMMParams.pathWeight] at hz
        | nil =>
          obtain ⟨t,ht,hf⟩ := hacc
          simp [cacheRow] at hf
          have ht' : (A.step q a ∩ A.accept).Nonempty :=
            ⟨t,Finset.mem_inter.mpr ⟨ht,hf⟩⟩
          refine CanonicalAtom.step l q b (a,.final,c) ([],[]) ?_ ?_ (.terminal c)
          · refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_biUnion.mpr
              ⟨.final,by simp [Program.succ,he,ht'],Finset.mem_image.mpr
                ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,by simp [productiveAux]⟩,rfl⟩⟩⟩
          · simp [firstSucc,Program.succ,he,ht',accepts]

def words (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ) (R : Finset Q)
    (b : Option (Fin h)) : Finset (Atom Sym h) :=
  (Finset.univ.image (fun x : (Fin k → Sym) × (Fin k → Fin h) =>
    (List.ofFn x.1,List.ofFn x.2))).filter fun z =>
      (A.evalFrom R z.1 ∩ A.accept).Nonempty ∧ 0 < atomWeight M.toHMMParams b z

theorem words_mem (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ) (R : Finset Q)
    (b : Option (Fin h)) (z : Atom Sym h) :
    z ∈ words A M k R b ↔ z.1.length = k ∧ z.2.length = k ∧
      (A.evalFrom R z.1 ∩ A.accept).Nonempty ∧ 0 < atomWeight M.toHMMParams b z := by
  constructor
  · intro hz
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨List.length_ofFn,List.length_ofFn,ha⟩
  · rintro ⟨hx,hy,ha⟩
    have rep {α : Type} (x : List α) (h : x.length = k) : ∃ f : Fin k → α, List.ofFn f = x := by
      rw [← h]
      exact ⟨x.get,List.ofFn_get x⟩
    obtain ⟨x,hx⟩ := rep _ hx
    obtain ⟨y,hy⟩ := rep _ hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_univ _,Prod.ext hx hy⟩,ha⟩

theorem words_mass (A : Constraint Sym Q) (M : HMM Sym h) (k : ℕ) (R : Finset Q)
    (b : Option (Fin h)) :
    ∑ z ∈ words A M k R b, atomWeight M.toHMMParams b z = suffixMass A M k R b := by
  let f := fun x : (Fin k → Sym) × (Fin k → Fin h) => (List.ofFn x.1,List.ofFn x.2)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨w,v⟩ he
    simpa [f,List.ofFn_injective.eq_iff] using he
  rw [words,Finset.sum_filter,Finset.sum_image hi.injOn,Fintype.sum_prod_type,suffixMass]
  refine Finset.sum_congr rfl fun x _ => ?_
  have aux (w : List Sym) (j : ℕ) (hj : w.length = j) : tailW M.toHMMParams b w =
      ∑ y : Fin j → Fin h, atomWeight M.toHMMParams b (w,List.ofFn y) := by subst j; rfl
  rw [aux _ k List.length_ofFn]
  split
  · rename_i ha
    refine Finset.sum_congr rfl fun y _ => ?_
    split
    · rfl
    · rename_i hn
      exact le_antisymm (pathWeight_nonneg M _ _ _)
        (le_of_not_gt fun hp => hn ⟨ha,hp⟩)
  · rename_i hn
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hn h.1)

theorem words_singleton (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (hl : l < n) (q : Q) (b : Option (Fin h)) :
    words A M (n-l) {q} b = atomSet A M n l q b := by
  ext z
  rw [words_mem,atomSet_mem]
  constructor
  · rintro ⟨hx,_,ha,hw⟩
    exact canonical_complete A M n l q b z.1 z.2
      (by simp [accepts,hl,ha,show l+z.1.length = n by omega]) hw
  · intro hz
    obtain ⟨ha,hy⟩ := hz.accepted
    simp only [accepts,decide_eq_true_eq] at ha
    exact ⟨by omega,by omega,ha.2.2,hz.positive⟩

theorem atomSet_exact (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (hl : l < n) (q : Q) (b : Option (Fin h)) :
    ∑ z ∈ atomSet A M n l q b, atomWeight M.toHMMParams b z = suffixMass A M (n-l) {q} b := by
  rw [← words_singleton A M n l hl q b,words_mass]

#print axioms words_mass
#print axioms atomSet_exact
end
end NFALM.Analysis
