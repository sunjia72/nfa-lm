import NFALM.Analysis.ScanCoverage
import NFALM.Analysis.SampledLoop
import NFALM.Analysis.Guarantees

/-! The decoder with measured candidate counts and finite token sampling.
The cost projection uses the indexed operations of the paper. Dropping it
gives the original adaptive program and the mixture of conditional PMFs. -/
namespace NFALM
open Analysis Program PaperAudit
open scoped Classical ENNReal
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

/-- Reserve dense setup and edge blocks. Charge each tagged candidate
for two reductions and at most m canonical probes. Charge the full
membership matrix when entering a layer, even if the run exits early. -/
def measuredUpfront (A : Constraint Sym Q) (n : ℕ) (p : Params ℝ)
    (v : Fin p.nu → ProbeTrace Q Sym h) :=
  let a : ℝ := Fintype.card Sym
  let m : ℝ := Fintype.card Q
  let d : ℝ := h
  a*n*m^2*d^2 + (∑ j, (a*n*m^2*d^2*slots p + (m+2)*(v j).2)) +
    eagerWork A n (fun j => (v j).1)

theorem measuredUpfront_le (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (v : Fin (thePar (h := h) A n ε δ).nu → ProbeTrace Q Sym h)
    (hv : v ∈ (probedPrecompute A M n ε δ).support) :
    measuredUpfront A n (thePar (h := h) A n ε δ) v ≤
      upfront A n (thePar (h := h) A n ε δ) (fun j => (v j).1) := by
  unfold measuredUpfront upfront
  dsimp only
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum ?_)) le_rfl
  intro j _
  apply add_le_add_right
  have hx := probe_coverage A M n ε δ (hidden_pos M) v hv j
  have hx' : ((v j).2:ℝ) ≤ (Fintype.card Sym:ℝ) * h * (v j).1.1.2 := by exact_mod_cast hx
  refine le_trans (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ (Fintype.card Q:ℝ)+2)) ?_
  have hz : 0 ≤ (Fintype.card Sym:ℝ) * Fintype.card Q * (v j).1.1.2 := by positivity
  linarith only [hz]

/-- A single execution produces a word and a cost. The two final summands
cover every potential productivity test and count the actual token trials. -/
def indexedGenerate (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (lm : Kernel Sym) : PMF (List Sym × ℝ) :=
  let p := thePar (h := h) A n ε δ
  (probedPrecompute A M n ε δ).bind fun v =>
    (sampledLoop A M n p (fun j => (v j).1.1.1) lm n [] (frontier A M [])).map
      fun o => (o.1.1, measuredUpfront A n p v + o.1.2 + ((productivityChecks A n h:ℝ) + o.2))

theorem indexedGenerate_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (lm : Kernel Sym) :
    (indexedGenerate A M n ε δ lm).map Prod.fst =
      generate pmfRandom (proportional lm) Real.log A M.toHMMParams n ε δ (lmOf lm) := by
  rw [← timedGenerate_eq, timedGenerate, ← probedPrecompute_eq, PMF.bind_map,
    indexedGenerate, PMF.map_bind, PMF.map_bind]
  congr 1
  funext v
  simp only [Function.comp_apply, useTraces, PMF.map_comp]
  rw [← sampledLoop_eq, PMF.map_comp]
  rfl

theorem indexedGenerate_le (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (lm : Kernel Sym) (out : List Sym × ℝ)
    (ho : out ∈ (indexedGenerate A M n ε δ lm).support) :
    ∃ u ∈ (timedGenerate A M n ε δ (proportional lm) (lmOf lm)).support,
      out.1 = u.1 ∧ out.2 ≤ u.2 + ((productivityChecks A n h:ℝ) + (Fintype.card Sym:ℝ)*n) := by
  let p := thePar (h := h) A n ε δ
  rw [indexedGenerate, PMF.mem_support_bind_iff] at ho
  obtain ⟨v,hv,ho⟩ := ho
  rw [PMF.mem_support_map_iff] at ho
  obtain ⟨o,ho,rfl⟩ := ho
  rw [timedGenerate, ← probedPrecompute_eq, PMF.bind_map]
  refine ⟨(o.1.1, upfront A n p (fun j => (v j).1) + o.1.2), ?_, rfl, ?_⟩
  · rw [PMF.mem_support_bind_iff]
    refine ⟨v,hv,?_⟩
    simp only [Function.comp_apply, useTraces, PMF.mem_support_map_iff]
    exact ⟨o.1, marginal_support ho Prod.fst (sampledLoop_eq A M n p _ lm n [] _), rfl⟩
  · exact add_le_add (add_le_add (measuredUpfront_le A M n ε δ v hv) le_rfl)
      (add_le_add le_rfl (by exact_mod_cast sampledLoop_trials A M n p _ lm n [] _ o ho))

/-- Every supported path satisfies the bound, including fallback and
truncation of any subset of the preprocessing repetitions. -/
theorem indexed_time_uniform (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (lm : Kernel Sym) (out : List Sym × ℝ) (ho : out ∈ (indexedGenerate A M n ε δ lm).support) :
    out.2 ≤ 3360000003*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
      (1+Real.log ((n:ℝ)*Fintype.card Q*h))*(1+Real.log (1/δ)) := by
  obtain ⟨u,hu,_,hb⟩ := indexedGenerate_le A M n ε δ lm out ho
  have hm : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hh := hidden_pos M
  have hx : (1:ℝ) ≤ (n:ℝ)*Fintype.card Q*h := by
    exact_mod_cast (show 1 ≤ n*Fintype.card Q*h from Nat.mul_pos (Nat.mul_pos hn hm) hh)
  have hl := Real.log_nonneg hx
  have hd' := Real.log_nonneg (show 1 ≤ 1/δ from ((one_lt_div hd.1).mpr hd.2).le)
  have hm' : (1:ℝ) ≤ (Fintype.card Q:ℝ)^3 := by exact_mod_cast Nat.one_le_pow 3 _ hm
  have hh' : (1:ℝ) ≤ (h:ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 _ hh
  have he' := he.1
  have hs : 1 ≤ (n:ℝ)/ε^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [he.2, show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hc : (Fintype.card Sym:ℝ)*n ≤ (Fintype.card Sym:ℝ)*n*((n:ℝ)/ε^2)*
      (Fintype.card Q:ℝ)^3*h^2*(1+Real.log ((n:ℝ)*Fintype.card Q*h))*(1+Real.log (1/δ)) := by
    calc
      _ = (Fintype.card Sym:ℝ)*n*1*1*1*1*1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  have hq : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast hm
  have hc2 : (productivityChecks A n h:ℝ) ≤ 2*(Fintype.card Sym:ℝ)*n*
      ((n:ℝ)/ε^2)*(Fintype.card Q:ℝ)^3*h^2*
      (1+Real.log ((n:ℝ)*Fintype.card Q*h))*(1+Real.log (1/δ)) := by
    have hc0 : (productivityChecks A n h:ℝ) ≤
        2*(Fintype.card Sym:ℝ)*n*(Fintype.card Q:ℝ)^2*h^2 := by
      exact_mod_cast productivity_checks A n h hh
    refine hc0.trans ?_
    calc
      _ = 2*(Fintype.card Sym:ℝ)*n*1*(Fintype.card Q:ℝ)^2*h^2*1*1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  refine hb.trans ((add_le_add (generation_time_uniform A M n hn ε δ he hd _ _ u hu)
    (add_le_add hc2 hc)).trans ?_)
  exact le_of_eq (by ring)

/-- Theorem 3 with the two logarithmic factors as printed in the paper. -/
theorem indexed_time (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (hx : 2 ≤ n*Fintype.card Q*h) (lm : Kernel Sym)
    (out : List Sym × ℝ) (ho : out ∈ (indexedGenerate A M n ε δ lm).support) :
    out.2 ≤ 30240000027*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
      Real.log ((n:ℝ)*Fintype.card Q*h)*Real.log (1/δ) := by
  have hx' : 2 ≤ (n:ℝ)*Fintype.card Q*h := by exact_mod_cast hx
  have hy : 2 ≤ 1/δ := (le_div_iff₀ hd.1).mpr (by linarith [hd.2])
  have h1 := log_scale hx'
  have h2 := log_scale hy
  have h3 := Real.log_nonneg (by linarith : 1 ≤ (n:ℝ)*Fintype.card Q*h)
  have h4 := Real.log_nonneg (by linarith : 1 ≤ 1/δ)
  refine (indexed_time_uniform A M n hn ε δ he ⟨hd.1,by linarith [hd.2]⟩ lm out ho).trans ?_
  calc
    _ ≤ 3360000003*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
        (3*Real.log ((n:ℝ)*Fintype.card Q*h))*(3*Real.log (1/δ)) := by gcongr
    _ = _ := by ring

/-- Joint statement for the main parameters. Erasure gives the adaptive
program. Its word law is the mixture over estimator coins. With probability
at least 1-δ over those coins the conditional word law is within nε of the
exact HMM-reweighted law. Acceptance and the operation bound hold even on
the exceptional event. -/
theorem generation_guarantees (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (hL : (A.lang n).Nonempty) (ε δ : ℝ)
    (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : δ ∈ Set.Ioo (0:ℝ) 1) (lm : Kernel Sym)
    (hΓ : ∀ k < n, ∀ x, 0 < (exactGenerator A M n lm).law k x →
      0 < normalizer lm (exactScore A M n) k x) :
    let adaptive := generate pmfRandom (proportional lm) Real.log A M.toHMMParams n ε δ (lmOf lm)
    let frozen := fun t => frozenLoop A n t (proportional lm) (lmOf lm) n []
    (indexedGenerate A M n ε δ lm).map Prod.fst = adaptive ∧
    adaptive = (programScores A M n ε δ).bind frozen ∧
    ENNReal.ofReal (1-δ) ≤ (programScores A M n ε δ).toOuterMeasure
      {t | tv (fun x : Fin n → Sym => (frozen t (List.ofFn x)).toReal)
        ((exactGenerator A M n lm).law n) ≤ n*ε} ∧
    ∀ out ∈ (indexedGenerate A M n ε δ lm).support,
      out.1 ∈ A.lang n ∧
      out.2 ≤ 3360000003*(Fintype.card Sym:ℝ)*n^2*(Fintype.card Q:ℝ)^3*h^2/ε^2*
        (1+Real.log ((n:ℝ)*Fintype.card Q*h))*(1+Real.log (1/δ)) := by
  have hproj := indexedGenerate_eq A M n ε δ lm
  refine ⟨hproj, (programScores_generate A M n ε δ _ _).symm,
    generate_distribution A M n hn hL ε δ he hd lm hΓ, ?_⟩
  intro out ho
  exact ⟨generate_accepts A M n hL ε δ hd lm out.1 (marginal_support ho Prod.fst hproj),
    indexed_time_uniform A M n hn ε δ he hd lm out ho⟩

#print axioms indexedGenerate_eq
#print axioms indexed_time_uniform
#print axioms indexed_time
#print axioms generation_guarantees
end
end NFALM
