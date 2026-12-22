import NFALM.Analysis.AtomTransfer
import NFALM.Analysis.OracleInvariant
namespace NFALM.Analysis
open Program
open scoped ENNReal Classical
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

abbrev Branch (Sym Q : Type) (h : ℕ) := Edge Sym Q h × Atom Sym h

def prependAtom (e : Edge Sym Q h) (z : Atom Sym h) : Atom Sym h :=
  (e.1 :: z.1, e.2.2 :: z.2)

def tagged (j : Branch Sym Q h) : Branch Sym Q h := (j.1, prependAtom j.1 j.2)

omit [DecidableEq Sym] [LinearOrder Q] in
theorem tagged_injective : Function.Injective (tagged (Sym := Sym) (Q := Q) (h := h)) := by
  rintro ⟨e,x,y⟩ ⟨f,u,v⟩ he
  simp [tagged,prependAtom] at he
  obtain ⟨rfl,⟨_,rfl⟩,_,rfl⟩ := he
  rfl

def candidates (E : Finset (Edge Sym Q h)) (S : Edge Sym Q h → Finset (Atom Sym h)) :=
  E.biUnion fun e => (S e).image fun z => tagged (e,z)

theorem tagged_mem (E : Finset (Edge Sym Q h)) (S : Edge Sym Q h → Finset (Atom Sym h))
    (j : Branch Sym Q h) : tagged j ∈ candidates E S ↔ j.1 ∈ E ∧ j.2 ∈ S j.1 := by
  constructor
  · intro hm
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp h
    have hje := tagged_injective heq
    subst j
    exact ⟨he,hz⟩
  · exact fun hm => Finset.mem_biUnion.mpr ⟨_,hm.1, Finset.mem_image.mpr ⟨_,hm.2,rfl⟩⟩

def dedup (A : Constraint Sym Q) (n l : ℕ) (q : Q) (T : Finset (Branch Sym Q h)) :=
  (T.filter fun ez => firstSucc A n l q ez.1.1 ez.2.1.tail = some ez.1.2.1).image Prod.snd

theorem dedup_mem (A : Constraint Sym Q) (n l : ℕ) (q : Q)
    (E : Finset (Edge Sym Q h)) (S : Edge Sym Q h → Finset (Atom Sym h))
    (T : Finset (Branch Sym Q h)) (ht : T ⊆ candidates E S)
    (j : Branch Sym Q h) (hj : firstSucc A n l q j.1.1 j.2.1 = some j.1.2.1) :
    prependAtom j.1 j.2 ∈ dedup A n l q T ↔ tagged j ∈ T := by
  constructor
  · intro hm
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hm
    obtain ⟨hkt,hfirst⟩ := Finset.mem_filter.mp hk
    obtain ⟨e,_,hs⟩ := Finset.mem_biUnion.mp (ht hkt)
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hs
    rcases e with ⟨a,u,b⟩
    rcases z with ⟨x,y⟩
    rcases j with ⟨⟨c,v,d⟩,w,t⟩
    simp only [tagged,prependAtom,Prod.mk.injEq,List.cons.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    have huv : u = v := Option.some.inj (hfirst.symm.trans hj)
    subst u
    exact hkt
  · exact fun hm => Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hm,hj⟩,rfl⟩

theorem query_dedup_mem (A : Constraint Sym Q) (n l : ℕ) (R : Finset Q)
    (T : Finset (Q × Atom Sym h)) (z : Atom Sym h) (q : Q)
    (hq : firstIn A n l R z.1 = some q) :
    z ∈ (T.filter fun j => firstIn A n l R j.2.1 = some j.1).image Prod.snd ↔ (q,z) ∈ T := by
  constructor
  · intro hm
    obtain ⟨⟨v,w⟩,hv,he⟩ := Finset.mem_image.mp hm
    change w = z at he
    subst w
    obtain ⟨ht,hf⟩ := Finset.mem_filter.mp hv
    have hvq : v = q := Option.some.inj (hf.symm.trans hq)
    subst v
    exact ht
  · exact fun hm => Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hm,hq⟩,rfl⟩

def atomWeight (M : HMMParams ℝ Sym h) (b : Option (Fin h)) (z : Atom Sym h) :=
  M.pathWeight b z.1 z.2

def childNode (s : Rep Q ℝ Sym h) (e : Edge Sym Q h) := s.node e.2.1 (some e.2.2)

variable [Fintype Sym]

/-- First reduction and canonical union. Distinct branches can share
a child, so the product on the right keeps its original index set. -/
theorem expand_product (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (par : Params ℝ) (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h))
    (hE : (edges A M n l q b).Nonempty)
    (hr : 0 < commonRate A M n l q s b hE)
    (F : Fin (par.ns * par.nt) → Finset (Branch Sym Q h))
    (hf : ∀ i, ∀ j ∈ F i, j.1 ∈ edges A M n l q b ∧
      firstSucc A n l q j.1.1 j.2.1 = some j.1.2.1 ∧
      0 < atomWeight M (some j.1.2.2) j.2) :
    let ρ := commonRate A M n l q s b hE
    ex (expand A M n par l q s b ρ) (fun T =>
      ∏ i, ∏ j ∈ F i, normalizedHit (T.getD i.val ∅) (tagged j).2 (ρ * atomWeight M b (tagged j).2)) =
      ∏ i, ∏ j ∈ F i, normalizedHit ((childNode s j.1).S i.val) j.2
        ((childNode s j.1).p * atomWeight M (some j.1.2.2) j.2) := by
  intro ρ
  let E := edges A M n l q b
  let p := fun j : Branch Sym Q h => ρ * M.psi j.1.1 b j.1.2.2 / (childNode s j.1).p
  let u := fun j : Branch Sym Q h => (childNode s j.1).p *
    atomWeight M (some j.1.2.2) (j.2.1.tail,j.2.2.tail)
  let v := fun j : Branch Sym Q h => ρ * atomWeight M b j.2
  unfold expand
  rw [row_product _ _ ∅ (fun i R => ∏ j ∈ F i, normalizedHit R (tagged j).2 (v (tagged j)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  let S := fun e => (childNode s e).S i.val
  simp only [pmf_bind_eq, pmf_pure_eq, ex_bind, ex_pure]
  refine Eq.trans (project_transfer (candidates E S) p (dedup A n l q) (F i) tagged
    (fun j => (tagged j).2) tagged_injective.injOn u v
    (fun T ht j hj => dedup_mem A n l q E S T ht j (hf i j hj).2.1) ?_) ?_
  · intro j hj _
    obtain ⟨he,_,hw⟩ := hf i j hj
    have hpsi : 0 < M.psi j.1.1 b j.1.2.2 := by
      obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
      obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨c,hc,hc'⟩ := Finset.mem_image.mp hy
      rw [← hc']
      exact (Finset.mem_filter.mp hc).2.1
    have hle : ρ * M.psi j.1.1 b j.1.2.2 ≤ (childNode s j.1).p :=
      (le_div_iff₀ hpsi).mp (Finset.inf'_le (fun e : Edge Sym Q h =>
        (childNode s e).p / M.psi e.1 b e.2.2) he)
    have hv : v (tagged j) = ρ * M.psi j.1.1 b j.1.2.2 * atomWeight M (some j.1.2.2) j.2 := by
      simp [v,tagged,prependAtom,atomWeight,HMMParams.pathWeight,mul_assoc]
    rw [hv]
    exact ⟨mul_pos (mul_pos hr hpsi) hw, mul_le_mul_of_nonneg_right hle hw.le,
      (mul_div_mul_right _ _ hw.ne').symm⟩
  · refine Finset.prod_congr rfl fun j hj => ?_
    have he : j.1 ∈ E := (hf i j hj).1
    simp only [normalizedHit, tagged_mem, he, true_and]
    rfl

theorem oracle_node_product (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (hk : par.kappa ∈ Set.Ico (0:ℝ) 1)
    (l : ℕ) (hl : l < n) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h))
    (hr : ready A M n par l q s b) (hE : (edges A M.toHMMParams n l q b).Nonempty)
    (F : Fin (par.ns * par.nt) → Finset (Branch Sym Q h))
    (hf : ∀ i, ∀ j ∈ F i, j.1 ∈ edges A M.toHMMParams n l q b ∧
      firstSucc A n l q j.1.1 j.2.1 = some j.1.2.1 ∧
      0 < atomWeight M.toHMMParams (some j.1.2.2) j.2) :
    ex (oracleNode A M n par l q s b) (fun d => ∏ i, ∏ j ∈ F i,
      normalizedHit (d.1.S i.val) (tagged j).2 (d.1.p * atomWeight M.toHMMParams b (tagged j).2)) =
      ∏ i, ∏ j ∈ F i, normalizedHit ((childNode s j.1).S i.val) j.2
        ((childNode s j.1).p * atomWeight M.toHMMParams (some j.1.2.2) j.2) := by
  let ρ := commonRate A M.toHMMParams n l q s b hE
  have hw := (edges_iff_mass A M n l hl q b).mp hE
  have hlo : (1-par.kappa)/suffixMass A M (n-l) {q} b ≤ ρ :=
    common_rate_lower A M n l q b par.kappa hk.2 _ hE hr
  have hρ := (div_pos (sub_pos.mpr hk.2) hw).trans_le hlo
  rw [oracleNode, dite_eq_left hE]
  simp only [ex_bind,ex_map]
  refine Eq.trans (ex_support_congr _ ?_) (expand_product A M.toHMMParams n par l q s b hE hρ F hf)
  intro T _
  let p := corrected par.kappa (suffixMass A M (n-l) {q} b) ρ (batchMedian par ρ T)
  obtain ⟨_,hp,hle⟩ := corrected_valid hk.1 hk.2 hw hlo (batchMedian par ρ T)
  let out := fun j : Branch Sym Q h => (tagged j).2
  have hinj (i) : Set.InjOn out (F i) := by
    rintro ⟨⟨a,u,c⟩,x,y⟩ hj ⟨⟨d,v,e⟩,w,t⟩ hj' he
    simp only [out,tagged,prependAtom,Prod.mk.injEq,List.cons.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    have huv : u = v := Option.some.inj ((hf i _ hj).2.1.symm.trans (hf i _ hj').2.1)
    subst u
    rfl
  have he := finish_product par ρ T p hp hle (fun i => (F i).image out)
    (atomWeight M.toHMMParams b) (by
      intro i z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hj,_,hwj⟩ := hf i j hj
      simpa [out,tagged,prependAtom,atomWeight,HMMParams.pathWeight] using
        mul_pos (productive_edge A M n l q b j.1 hj).1 hwj)
  simp only [Finset.prod_image (hinj _)] at he
  refine Eq.trans (ex_support_congr _ ?_) he
  intro d hd
  have hd' := finish_rate par ρ T p d hd
  rw [hd']

#print axioms oracle_node_product
#print axioms query_dedup_mem
end
end NFALM.Analysis
