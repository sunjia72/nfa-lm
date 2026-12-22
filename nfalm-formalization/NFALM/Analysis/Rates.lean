import NFALM.Analysis.SuffixMass
import NFALM.Analysis.BlockMoments

/-! Rate invariants for the analysis-only oracle correction. -/
namespace NFALM.Analysis
open Program
noncomputable section

def tentative (ρ w : ℝ) := if w = 0 then ρ else min ρ w⁻¹
def accurate (κ W p : ℝ) := (1-κ)/W ≤ p ∧ p ≤ (1+κ)/W
open Classical in
def corrected (κ W ρ w : ℝ) :=
  if accurate κ W (tentative ρ w) then tentative ρ w else (1-κ)/W

theorem tentative_accurate {κ W ρ w : ℝ} (hk : 0 ≤ κ) (hu : κ < 1)
    (hw : 0 < W) (hr : (1-κ)/W ≤ ρ)
    (h : W/(1+κ) ≤ w ∧ w ≤ W/(1-κ)) :
    accurate κ W (tentative ρ w) := by
  have hp : 0 < 1-κ := sub_pos.mpr hu
  have hw' := (div_pos hw (by positivity : 0 < 1+κ)).trans_le h.1
  have h1 := (le_div_iff₀ hp).mp h.2
  have h2 := (div_le_iff₀ (by positivity : 0 < 1+κ)).mp h.1
  rw [tentative, ite_eq_right hw'.ne', ← one_div]
  refine ⟨le_min hr ?_, min_le_of_right_le ?_⟩
  · rw [div_le_div_iff₀ hw hw']; nlinarith
  · rw [div_le_div_iff₀ hw' hw]; nlinarith

theorem corrected_valid {κ W ρ : ℝ} (hk : 0 ≤ κ) (hu : κ < 1)
    (hw : 0 < W) (hr : (1-κ)/W ≤ ρ) (w : ℝ) :
    accurate κ W (corrected κ W ρ w) ∧ 0 < corrected κ W ρ w ∧ corrected κ W ρ w ≤ ρ := by
  have hl := div_pos (sub_pos.mpr hu) hw
  unfold corrected
  split
  · rename_i ha
    refine ⟨ha, hl.trans_le ha.1, ?_⟩
    unfold tentative
    split <;> simp
  · exact ⟨⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hw.le⟩, hl, hr⟩

variable {Sym Q : Type} [Fintype Sym] [LinearOrder Q] [DecidableEq Sym] {h : ℕ}
def stateMass (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (u : UState Q) (b : Option (Fin h)) : ℝ :=
  match u with
  | .final => 1
  | .mid l q => suffixMass A M (n-l) {q} b

theorem productive_edge (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (q : Q) (b : Option (Fin h)) (e : Edge Sym Q h)
    (he : e ∈ edges A M.toHMMParams n l q b) :
    0 < M.psi e.1 b e.2.2 ∧ 0 < stateMass A M n e.2.1 (some e.2.2) ∧
    M.psi e.1 b e.2.2 * stateMass A M n e.2.1 (some e.2.2) ≤ suffixMass A M (n-l) {q} b := by
  obtain ⟨a,_,houter⟩ := Finset.mem_biUnion.mp he
  obtain ⟨u,hu,hc⟩ := Finset.mem_biUnion.mp houter
  obtain ⟨c,hfc,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨_,hψ,hp⟩ := Finset.mem_filter.mp hfc
  refine ⟨hψ, ?_⟩
  unfold Program.succ at hu
  split at hu
  · rename_i hl
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    have hw := (productive_iff_mass A M (n-(l+1)) (l+1) n (by omega) (by omega) t (some c)).mp hp
    exact ⟨hw, by rw [show n-l = n-(l+1)+1 by omega]; exact edge_mass_le A M _ q b a c ht⟩
  · split at hu
    · rename_i hl
      have hf := Finset.mem_singleton.mp hu
      subst u
      obtain ⟨t,hinter⟩ := hl.2
      obtain ⟨ht,ha⟩ := Finset.mem_inter.mp hinter
      have hn := hl.1
      have hm := edge_mass_le A M 0 q b a c ht
      rw [suffixMass_zero_depth, ite_eq_left ha] at hm
      exact ⟨zero_lt_one, by rw [show n-l = 1 by omega]; exact hm⟩
    · simp at hu

theorem common_rate_lower (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (q : Q) (b : Option (Fin h)) (κ : ℝ) (hu : κ < 1)
    (p : Edge Sym Q h → ℝ) (hE : (edges A M.toHMMParams n l q b).Nonempty)
    (hp : ∀ e ∈ edges A M.toHMMParams n l q b, (1-κ)/stateMass A M n e.2.1 (some e.2.2) ≤ p e) :
    (1-κ)/suffixMass A M (n-l) {q} b ≤
      (edges A M.toHMMParams n l q b).inf' hE (fun e => p e / M.psi e.1 b e.2.2) := by
  apply Finset.le_inf'
  intro e he
  obtain ⟨hψ,hw,hle⟩ := productive_edge A M n l q b e he
  refine le_trans ?_ (div_le_div_of_nonneg_right (hp e he) hψ.le)
  have hW := (mul_pos hψ hw).trans_le hle
  rw [le_div_iff₀ hψ, div_mul_eq_mul_div, div_le_div_iff₀ hW hw]
  nlinarith [mul_le_mul_of_nonneg_left hle (sub_pos.mpr hu).le]

end
end NFALM.Analysis
