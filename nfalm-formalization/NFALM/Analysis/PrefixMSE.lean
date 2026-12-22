import NFALM.Analysis.MedianMSE
import NFALM.Analysis.TheoremProof
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [DecidableEq Sym] [LinearOrder Q] [Fintype Sym] {h : ℕ}

set_option maxHeartbeats 600000 in
theorem matrix_mse (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < par.nt)
    (hs : 16*((n:ℝ)+1)/(par.kappa^2 * (1-par.kappa)) ≤ par.ns)
    (x : Fin n → Sym) (i : Fin n) (hi : i.val+1 < n) :
    ex (matrixLaw A M n par x) (fun v => ENNReal.ofReal
      ((rel (completionProb A M n (pref x i)) (combine M.toHMMParams (pref x i) (v i))-1)^2)) ≤
      ENNReal.ofReal (par.kappa^2/8) := by
  let W := completionProb A M n (pref x i)
  let U := massAt A M n x i
  let z := posterior M.toHMMParams (pref x i)
  have hu (b) : 0 ≤ U b := suffixMass_nonneg A M _ _ _
  have hz (b) : 0 ≤ z b := posterior_nonneg M _ _
  by_cases hw : W = 0
  · unfold W at hw
    simp [rel,hw]
  have hp := lt_of_le_of_ne (completionProb_nonneg A M n (pref x i)) (Ne.symm hw)
  have hlen : (pref x i).length < n := by rwa [pref_length]
  have hne : pref x i ≠ [] := by
    intro he
    have h := pref_length x i
    rw [he,List.length_nil] at h
    omega
  have he : W = ∑ b, z b * U b := completion_posterior A M n _ hne hlen
  have h0 := hk.1
  have h1 := sub_pos.mpr hk.2
  have hn : 0 < par.ns := by
    have h' : 0 < (par.ns:ℝ) := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast h'
  apply mixture_mse _ (fun b => z b * U b / W) (fun v b => rel (U b) (v i b))
  · exact fun b => div_nonneg (mul_nonneg (hz b) (hu b)) hp.le
  · rw [← Finset.sum_div,← he,div_self hw]
  · intro v hv
    change rel W (∑ b, z b * v i b) = _
    rw [rel,ite_eq_right hw,Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : U b = 0
    · have hm := zero_on_support A M n par x i b hi (not_lt.mpr hb.le) v hv
      simp [hb,hm]
    · rw [rel,ite_eq_right hb]
      field_simp
  · intro b
    exact relative_mse (matrixLaw A M n par x) n par hk ht hs (U b) (fun v => v i b) (fun hb =>
      query_witness A M n par ⟨hk.1.le,hk.2⟩ hn x (i,b)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hb⟩)) (hu b)

def queryDraw (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (s : Rep Q ℝ Sym h) (y : List Sym) :=
  estimateRep pmfRandom A M.toHMMParams n par y (A.evalFrom {A.start} y) s

theorem prefix_mse (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (hk : par.kappa ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < par.nt)
    (hs : 16*((n:ℝ)+1)/(par.kappa^2 * (1-par.kappa)) ≤ par.ns)
    (x : Fin n → Sym) (i : Fin n) (hi : i.val+1 < n) :
    ex (oracle A M n par) (fun t => ex (queryDraw A M n par t.1.1 (pref x i)) fun v =>
      ENNReal.ofReal ((rel (completionProb A M n (pref x i)) v - 1)^2)) ≤
        ENNReal.ofReal (par.kappa^2/8) := by
  have hm := matrix_mse A M n par hk ht hs x i hi
  rw [matrixLaw,ex_bind] at hm
  unfold queryDraw
  simp_rw [estimate_factor,ex_map]
  refine le_trans (ex_support_congr _ ?_).le hm
  intro t _
  have he := (ex_map (fun v : Fin n → Fin h → ℝ => v i) (ofFnM n fun j => ofFnM h (cellLaw A M.toHMMParams n par (pref x j) t.1.1))
    (fun u => ENNReal.ofReal ((rel (completionProb A M n (pref x i))
      (combine M.toHMMParams (pref x i) u)-1)^2)))
  rw [ofFnM_marginal] at he
  exact he

#print axioms prefix_mse
end
end NFALM.Analysis
