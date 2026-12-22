import NFALM.Analysis.TimedLoop
import NFALM.Analysis.PreCost

/-! Aggregate the upfront and path-dependent work of a single execution.
Dense precomputation reserves the state/edge slots even on early exit.
Atom processing and eager cache columns are charged from the trace.
The online charge is only incurred for steps that actually run. -/
namespace NFALM.Analysis
open Program
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

abbrev Traces (Q Sym : Type) (h : ℕ) (p : Params ℝ) :=
  Fin p.nu → (Rep Q ℝ Sym h × ℕ) × ℕ

def upfront (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ) (v : Traces Q Sym h p) :=
  let a : ℝ := Fintype.card Sym
  let m : ℝ := Fintype.card Q
  let d : ℝ := h
  a*n*m^2*d^2 + (∑ j, (a*n*m^2*d^2*slots p + a*(m+d*(m+2))*(v j).1.2)) +
    eagerWork A n v

def useTraces (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) (v : Traces Q Sym h p) :=
  (timedLoop A M n p (fun j => (v j).1.1) draw lm n [] (frontier A M [])).map
    fun out => (out.1,upfront A n p v + out.2)

theorem useTraces_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) (v : Traces Q Sym h p) :
    (useTraces A M n p draw lm v).map Prod.fst =
      fusedLoop A M n ⟨p,List.ofFn fun j => (v j).1.1⟩ draw lm n [] := by
  rw [useTraces,PMF.map_comp]
  exact timedLoop_eq A M n p _ draw lm n [] (by simp)

omit [LinearOrder Sym] in
theorem upfront_online (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ) (v : Traces Q Sym h p)
    :
    upfront A n p v + spent A n p (fun j => (v j).1.1) n ≤
      work A n p (fun j => (v j).1) + eagerWork A n v := by
  refine le_trans (add_le_add le_rfl (spent_bound A n p (fun j => (v j).1.1))) ?_
  unfold upfront work repWork onlineWork baseWork tokenOps
  dsimp only
  simp only [Finset.sum_add_distrib]
  exact le_of_eq (by ring)

theorem useTraces_bound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) (v : Traces Q Sym h p)
    (out : List Sym × ℝ) (ho : out ∈ (useTraces A M n p draw lm v).support) :
    out.2 ≤ work A n p (fun j => (v j).1) + eagerWork A n v +
      fallbackOps (Fintype.card Sym) (Fintype.card Q) h n := by
  rw [useTraces, PMF.mem_support_map_iff] at ho
  obtain ⟨w,hw,rfl⟩ := ho
  have hb := timedLoop_bound A M n p (fun j => (v j).1.1) draw lm n [] (by simp) w hw
  have hz : spent A n p (fun j => (v j).1.1) 0 = 0 := by simp [spent]
  rw [List.length_nil,hz,add_zero] at hb
  dsimp only
  linarith [upfront_online A n p v]

theorem combined_bound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (ε δ : ℝ) (he : 0 < ε)
    (v : Traces Q Sym h (thePar (h := h) A n ε δ))
    (hv : v ∈ (cachedPrecompute A M n ε δ).support) :
    let p := thePar (h := h) A n ε δ
    work A n p (fun j => (v j).1) + eagerWork A n v +
      fallbackOps (Fintype.card Sym) (Fintype.card Q) h n ≤
      2*(3+392*(p.nu:ℝ))*Fintype.card Sym*n*(Fintype.card Q:ℝ)^3*h^2*slots p := by
  intro p
  have hh := hidden_pos M
  have hm : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have ht := marginal_support hv (fun v j => (v j).1) (cachedPrecompute_eq A M n ε δ)
  have hw := work_bound A M.toHMMParams n hn hh hm ε δ he p rfl (fun j => (v j).1)
    (fun j => marginal_support ht (fun t => t j) (ofFnM_marginal p.nu
      (fun _ => scanned A M.toHMMParams n p (schedule A n) Rep.init) j))
  have hc := eagerWork_bound A M n hn hh ε δ he v hv
  have hf := baseWork_bound (Fintype.card Sym) n (Fintype.card Q) h p
    (by positivity) (by positivity) (by exact_mod_cast hm) (by exact_mod_cast hh)
  have hf' : fallbackOps (Fintype.card Sym) (Fintype.card Q) h n ≤
      baseWork (Fintype.card Sym) n (Fintype.card Q) h := by
    unfold fallbackOps tokenOps baseWork
    exact le_add_of_nonneg_left (by positivity)
  have hp : 0 ≤ slots p := zero_le_one.trans (slots_pos p)
  have h0 : 0 ≤ (p.nu:ℝ)*Fintype.card Sym*n*(Fintype.card Q:ℝ)^3*h^2*slots p := by positivity
  linarith only [hw,hc,hf'.trans hf,h0]

#print axioms useTraces_eq
#print axioms combined_bound
end
end NFALM.Analysis
