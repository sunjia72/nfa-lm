import NFALM.Analysis.Incremental
import NFALM.Analysis.PathCost

/-! The costed, indexed implementation of the main algorithm. The output
projection is exactly the original generation law for the same LM and draw.
The charge counts indexed operations in the appendix model, with exact
arithmetic, random thinning, cached membership and linear-time selection.
It excludes LM inference and assumes a linear scan for categorical sampling. -/
namespace NFALM
open Analysis Program
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

def timedGenerate (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) : PMF (List Sym × ℝ) :=
  (incrementalPrecompute A M n ε δ).bind
    (useTraces A M n (thePar (h := h) A n ε δ) draw lm)

theorem timedGenerate_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) :
    (timedGenerate A M n ε δ draw lm).map Prod.fst =
      generate pmfRandom draw Real.log A M.toHMMParams n ε δ lm := by
  rw [timedGenerate,incrementalPrecompute_eq,PMF.map_bind,← fusedGenerate_eq,
      fusedGenerate,← timedPrecompute_eq,← cachedPrecompute_eq]
  simp only [PMF.bind_map,useTraces_eq]
  rfl

/-- Uniform bound for every output and cost in the support, covering
δ arbitrarily close to one and the one-state, one-token-length case. -/
theorem generation_time_uniform (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ)
    (out : List Sym × ℝ) (ho : out ∈ (timedGenerate A M n ε δ draw lm).support) :
    out.2 ≤ 3360000000*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
      (1+Real.log ((n:ℝ)*Fintype.card Q*h))*(1+Real.log (1/δ)) := by
  rw [timedGenerate,incrementalPrecompute_eq,PMF.mem_support_bind_iff] at ho
  obtain ⟨v,hv,ho⟩ := ho
  let p := thePar (h := h) A n ε δ
  have hh := hidden_pos M
  have hm : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have h1 := (useTraces_bound A M n p draw lm v out ho).trans
    (combined_bound A M n hn ε δ he.1 v hv)
  have h2 := slots_bound A n h ε δ hn hm hh he
  have h3 := outer_bound n h (cardQu A n) ε δ hd
  have h4 : 0 ≤ slots p := zero_le_one.trans (slots_pos p)
  have h5 := Real.log_nonneg (show 1 ≤ 1/δ from ((one_lt_div hd.1).mpr hd.2).le)
  refine h1.trans ?_
  calc
    _ ≤ 2*(3200*(1+Real.log (1/δ)))*Fintype.card Sym*n*(Fintype.card Q:ℝ)^3*h^2*
        (525000*((n:ℝ)/ε^2)*(1+Real.log ((n:ℝ)*Fintype.card Q*h))) := by gcongr
    _ = _ := by ring

/-- Theorem 3, in the indexed operation model. Every supported execution
of the costed generator satisfies the bound, including early failures and
paths that take the completion branch. -/
theorem generation_time (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (hx : 2 ≤ n*Fintype.card Q*h)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ)
    (out : List Sym × ℝ) (ho : out ∈ (timedGenerate A M n ε δ draw lm).support) :
    out.2 ≤ 30240000000*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
      Real.log ((n:ℝ)*Fintype.card Q*h)*Real.log (1/δ) := by
  have hx' : 2 ≤ (n:ℝ)*Fintype.card Q*h := by exact_mod_cast hx
  have hy : 2 ≤ 1/δ := (le_div_iff₀ hd.1).mpr (by linarith [hd.2])
  have h1 := log_scale hx'
  have h2 := log_scale hy
  have h3 := Real.log_nonneg (by linarith : 1 ≤ (n:ℝ)*Fintype.card Q*h)
  have h4 := Real.log_nonneg (by linarith : 1 ≤ 1/δ)
  refine (generation_time_uniform A M n hn ε δ he ⟨hd.1,by linarith [hd.2]⟩ draw lm out ho).trans ?_
  calc
    _ ≤ 3360000000*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
        (3*Real.log ((n:ℝ)*Fintype.card Q*h))*(3*Real.log (1/δ)) := by gcongr
    _ = _ := by ring

#print axioms timedGenerate_eq
#print axioms generation_time_uniform
#print axioms generation_time
end
end NFALM
