import NFALM.Analysis.Scale
import NFALM.Analysis.Positive

namespace NFALM
open Analysis Program
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [Fintype Q] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

def timedPrecompute (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  let p := thePar (h := h) A n ε δ
  ofFnM p.nu fun _ => scanned A M.toHMMParams n p (schedule A n) Rep.init

/-- Discarding scan counts gives exactly the original precomputation. -/
theorem timedPrecompute_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :
    (timedPrecompute A M n ε δ).map (fun v =>
      PreState.mk (thePar (h := h) A n ε δ) (List.ofFn fun j => (v j).1)) =
    precompute pmfRandom Real.log A M.toHMMParams n ε δ := by
  let p := thePar (h := h) A n ε δ
  have hm := ofFnM_map p.nu (fun _ => scanned A M.toHMMParams n p (schedule A n) Rep.init)
    (fun _ => Prod.fst)
  simp only [scanned_eq] at hm
  unfold precompute
  simp only [pmf_bind_eq,pmf_pure_eq]
  rw [mapM_const_pmf' _ _ _ (List.length_range), ← map_eq_bind,hm,PMF.map_comp,PMF.map_comp]
  rfl

/-- A uniform finite-size bound retaining the additive ceiling terms. -/
theorem time_uniform (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (hn : 0 < n)
    (hh : 0 < h) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (v : Fin (thePar (h := h) A n ε δ).nu → Rep Q ℝ Sym h × ℕ)
    (hv : v ∈ (timedPrecompute A M n ε δ).support) :
    work A n (thePar (h := h) A n ε δ) v ≤
      1680000000*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
        (1+Real.log ((n:ℝ)*Fintype.card Q*h))*(1+Real.log (1/δ)) := by
  let p := thePar (h := h) A n ε δ
  have hm : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have h1 := work_bound A M.toHMMParams n hn hh hm ε δ he.1 p rfl v
    (fun j => marginal_support hv (fun v => v j) (ofFnM_marginal p.nu
      (fun _ => scanned A M.toHMMParams n p (schedule A n) Rep.init) j))
  have h2 := slots_bound A n h ε δ hn hm hh he
  have h3 := outer_bound n h (cardQu A n) ε δ hd
  have h4 : 0 ≤ slots p := le_trans zero_le_one (slots_pos p)
  have h5 := Real.log_nonneg (show 1 ≤ 1/δ from ((one_lt_div hd.1).mpr hd.2).le)
  refine h1.trans ?_
  calc
    _ ≤ 3200*(1+Real.log (1/δ))*Fintype.card Sym*n*(Fintype.card Q:ℝ)^3*h^2*
        (525000*((n:ℝ)/ε^2)*(1+Real.log ((n:ℝ)*Fintype.card Q*h))) := by
      gcongr
    _ = _ := by ring

/-- Theorem 3. An explicit constant in the paper's asymptotic regime.
The cost is pathwise, including failed repetitions. -/
theorem time_complexity (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (hn : 0 < n)
    (hh : 0 < h) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (hx : 2 ≤ n*Fintype.card Q*h)
    (v : Fin (thePar (h := h) A n ε δ).nu → Rep Q ℝ Sym h × ℕ)
    (hv : v ∈ (timedPrecompute A M n ε δ).support) :
    work A n (thePar (h := h) A n ε δ) v ≤
      15120000000*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
        Real.log ((n:ℝ)*Fintype.card Q*h)*Real.log (1/δ) := by
  have hx' : 2 ≤ (n:ℝ)*Fintype.card Q*h := by exact_mod_cast hx
  have hy : 2 ≤ 1/δ := (le_div_iff₀ hd.1).mpr (by linarith [hd.2])
  have h1 := log_scale hx'
  have h2 := log_scale hy
  have h3 := Real.log_nonneg (by linarith : 1 ≤ (n:ℝ)*Fintype.card Q*h)
  have h4 := Real.log_nonneg (by linarith : 1 ≤ 1/δ)
  refine (time_uniform A M n hn hh ε δ he ⟨hd.1,by linarith [hd.2]⟩ v hv).trans ?_
  calc
    _ ≤ 1680000000*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
        (3*Real.log ((n:ℝ)*Fintype.card Q*h))*(3*Real.log (1/δ)) := by gcongr
    _ = _ := by ring

#print axioms timedPrecompute_eq
#print axioms time_uniform
#print axioms time_complexity
end
end NFALM
