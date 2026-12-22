import NFALM.Analysis.QueryWitness
import NFALM.Analysis.RowBound
import NFALM.Analysis.Query
import NFALM.Analysis.StateEstimates
import NFALM.Analysis.OracleInvariant
import NFALM.Analysis.OracleOverflow
import NFALM.Analysis.Coupling
import NFALM.Analysis.EmptyLanguage
import NFALM.Analysis.Overflow
import NFALM.Analysis.Posterior
import NFALM.Analysis.Rates
import NFALM.Analysis.Amplification
import NFALM.Analysis.BlockMoments
import NFALM.Analysis.Thinning
import NFALM.Analysis.Uninterrupted

/-!
# Proof of `thm:prefix-accuracy` (sections/5_proof_sketch.tex:68-79)

`NFALM.Analysis.prefixAccuracy` is proved here as the paper's assembly
(sections/99_appendix.tex:632-696) using the single-repetition bound `rep_bad_le`.

* **Reorganisation of the law** (`prefixQueryLaw_eq`). `prefixQueryLaw` runs one
  `precompute` (the `n_u` repetitions) and then, prefix by prefix, every repetition's
  `estimateRep` with fresh coins. Commuting binds in `PMF` (`ofFnM_transpose`,
  `ofFnM_bind_iid`) rewrites it as the pushforward under the output rule of `compute`
  (`computeOut`) of `n_u` i.i.d. copies of `repLaw`: one repetition of `precompute`
  together with that repetition's estimates for all `n` prefixes. This is the paper's
  "these events are independent across `j`".
* **Per-repetition failure** (`rep_bad_le`). `P[repBad] ≤ 3/16`, where
  `repBad` says some non-terminal prefix estimate lies outside `(1 ± κ)^{-1} P`. This is
  the paper's `P[(C^j)^c] + 1/16 ≤ 3/16` and carries all of its probabilistic analysis.
* **Amplification** (`iid_majority_bad`, `nu_bound`). A Markov bound on `4^{#bad}`
  gives `P[#bad ≥ n_u/2] ≤ (25/32)^{n_u} ≤ e^{-n_u/8} ≤ δ`. This replaces the paper's
  appeal to Hoeffding's inequality (sections/99_appendix.tex:326, 654-663) by an
  elementary argument, so no borrowed result is needed.
* **Deterministic step.** Off that event, for each prefix: `ℓ = n` is answered exactly by
  the terminal clause (it equals the `x.length = n` branch of `completionProb`); a
  zero-likelihood prefix gets `0 = P` (`likelihood_eq_prefixProb`); otherwise a strict
  majority of repetition estimates lies in `(1 ± κ)^{-1} P`, hence so does the lower
  median (`median_mem_of_majority`), and `kappa_interval` gives `(1 ± ε) P`.

The theorem does not use `hprior` (`Prior` is empty).
-/

set_option autoImplicit false

open scoped ENNReal

namespace NFALM.Analysis
open NFALM.Program



section Program
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

/-- INTERNAL: the parameter block used by `prefixQueryLaw`. -/
noncomputable abbrev thePar (A : Constraint Sym Q) (n : ℕ) (ε δ : ℝ) : Params ℝ :=
  params Real.log ε δ n h (cardQu A n)

/-- INTERNAL: the output rule of `compute` given the per-repetition estimates. -/
noncomputable def computeOut (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ) (y : List Sym)
    (es : List ℝ) : ℝ :=
  if y.length = n then (if (A.evalFrom {A.start} y ∩ A.accept).Nonempty then 1 else 0)
  else if likelihood M y = 0 then 0 else median es

omit [Fintype Q] in
/-- INTERNAL: `compute` as a pushforward of the per-repetition estimates through `computeOut`. -/
theorem compute_pmf_eq (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (st : PreState Q ℝ Sym h) (y : List Sym) :
    compute pmfRandom A M n st y =
      PMF.map (computeOut A M n y)
        (st.reps.mapM (estimateRep pmfRandom A M n st.par y (A.evalFrom {A.start} y))) := by
  unfold compute computeOut
  by_cases h1 : y.length = n
  · simp only [h1, ite_true, pmf_pure_eq]; symm; exact PMF.map_const _ _
  · by_cases h2 : likelihood M y = 0
    · simp only [h1, h2, ite_true, ite_false, pmf_pure_eq]; symm; exact PMF.map_const _ _
    · simp only [h1, h2, ite_false, pmf_bind_eq, pmf_pure_eq]; rfl

/-- INTERNAL: one repetition of `precompute`. -/
noncomputable def repRun (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :
    PMF (Rep Q ℝ Sym h) :=
  runRep pmfRandom A M.toHMMParams n (thePar (h := h) A n ε δ) (schedule A n) Rep.init

/-- INTERNAL: the estimates of one repetition for every prefix, with fresh coins per prefix. -/
noncomputable def repEsts (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) (r : Rep Q ℝ Sym h) : PMF (Fin n → ℝ) :=
  ofFnM n fun l => estimateRep pmfRandom A M.toHMMParams n (thePar (h := h) A n ε δ)
    ((List.ofFn x).take (l.val + 1)) (A.evalFrom {A.start} ((List.ofFn x).take (l.val + 1))) r

/-- INTERNAL: law of one repetition's estimates `(P̂^j(α | x_{1:ℓ}))_ℓ`. -/
noncomputable def repLaw (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) : PMF (Fin n → ℝ) :=
  (repRun A M n ε δ).bind (repEsts A M n ε δ x)

/-- INTERNAL: the experiment of the theorem is the pushforward of `n_u` i.i.d. copies of `repLaw` (independence across repetitions `j`). TEXLINE: sections/99_appendix.tex:654 -/
theorem prefixQueryLaw_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) :
    prefixQueryLaw A M n ε δ x =
      PMF.map (fun E l => computeOut A M.toHMMParams n ((List.ofFn x).take (l.val + 1))
          (List.ofFn fun j => E j l))
        (ofFnM (thePar (h := h) A n ε δ).nu fun _ => repLaw A M n ε δ x) := by
  unfold prefixQueryLaw prefixQueries precompute
  simp only [pmf_bind_eq, pmf_pure_eq, PMF.bind_bind, PMF.pure_bind]
  rw [mapM_const_pmf' _ _ _ (List.length_range)]
  simp only [map_eq_bind, PMF.bind_bind, PMF.pure_bind, compute_pmf_eq, mapM_ofFn_pmf]
  simp only [← map_eq_bind]
  simp only [ofFnM_map]
  unfold repLaw
  rw [← ofFnM_bind_iid _ (fun _ => repRun A M n ε δ) (fun _ => repEsts A M n ε δ x), PMF.map_bind]
  congr 1; funext a
  rw [ofFnM_transpose, PMF.map_comp]
  rfl

end Program

/-! ### The per-repetition failure bound (the paper's core analysis) -/

section RepBad
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

/-- INTERNAL: repetition `j` is *bad* for the fixed word `x` when, for some non-terminal
prefix `x_{1:ℓ}` (`ℓ = l + 1 < n`), its estimate `P̂^j(α | x_{1:ℓ})` lies outside
`(1 ± κ)^{-1} P_hmm(α | x_{1:ℓ})` with `κ = ε/(6+ε)` (the paper's event `⋃_ℓ E_ℓ^j`,
judged on the estimate values only). The terminal prefix `ℓ = n` is excluded: `compute`
answers it exactly.
TEXLINE: sections/99_appendix.tex:620-660 -/
def repBad (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε : ℝ) (x : Fin n → Sym) :
    Set (Fin n → ℝ) :=
  {e | ∃ l : Fin n, l.val + 1 < n ∧
    ¬ (completionProb A M n ((List.ofFn x).take (l.val + 1)) / (1 + ε / (6 + ε)) ≤ e l ∧
        e l ≤ completionProb A M n ((List.ofFn x).take (l.val + 1)) / (1 - ε / (6 + ε)))}
/-- Event A of Lemma 1, expressed using the rates actually recorded by the program. -/
def stateViolation (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε : ℝ) :
    Set (Rep Q ℝ Sym h) :=
  {s | ∃ l < n, ∃ q ∈ layerStates A l, ∃ b ∈ labels h l,
    let W := suffixMass A M (n-l) {q} b
    let κ := ε/(6+ε)
    0 < W ∧ ¬ ((1-κ)/W ≤ (s.node (.mid l q) b).p ∧ (s.node (.mid l q) b).p ≤ (1+κ)/W)}

noncomputable def fullCore (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  uninterrupted A M.toHMMParams n (thePar (h := h) A n ε δ) (schedule A n) Rep.init
theorem hidden_pos (M : HMM Sym h) : 0 < h := by
  by_contra! hn
  obtain rfl : h = 0 := by omega
  have hsum := M.init_sum
  simp at hsum

/-- The overflow term in CoreBounds follows from unit sample estimates. -/
theorem overflow_main (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hc : ∀ l ∈ Finset.range (n+1), ∀ u ∈ layer A n l, ∀ b ∈ labels h l,
      ∀ r ∈ Finset.range ((thePar (h := h) A n ε δ).ns * (thePar (h := h) A n ε δ).nt),
      goodCost (fullCore A M n ε δ) {v | v.1 ∈ stateViolation A M n ε}
        (fun v => ((v.1.node u b).S r).card) ≤ ENNReal.ofReal (1 + ε/(6+ε))) :
    (fullCore A M n ε δ).toOuterMeasure
      {u | u.1 ∉ stateViolation A M n ε ∧ (thePar (h := h) A n ε δ).theta ≤ u.2}
    ≤ ENNReal.ofReal (1/16) := by
  have hh := hidden_pos M
  have hq : 0 < cardQu A n := by
    unfold cardQu
    rw [Finset.sum_range_succ]
    simp [layer]
  have he0 := he.1
  have hk : 0 < ε/(6+ε) := by positivity
  have hu : 0 < 1-ε/(6+ε) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hlog : 0 < Real.log (16 * (h:ℝ) * (cardQu A n : ℝ)) := by
    apply Real.log_pos
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hq' : (1:ℝ) ≤ cardQu A n := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (cardQu A n : ℝ))]
  refine overflow_from_rows A M.toHMMParams n (thePar (h := h) A n ε δ) hh ?_ ?_ ?_ ?_
    (stateViolation A M n ε) hc
  · exact add_pos zero_lt_one hk
  · unfold thePar params
    dsimp only
    exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 8) hlog)
  · exact Nat.le_ceil _

#print axioms overflow_main

open scoped Classical in
/-- Explicit obligations for the uninterrupted core, with fresh query coins
integrated out in the third bound. -/
structure CoreBounds (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) : Prop where
  states : (fullCore A M n ε δ).toOuterMeasure {u | u.1 ∈ stateViolation A M n ε}
    ≤ ENNReal.ofReal (1/16)
  overflow : (fullCore A M n ε δ).toOuterMeasure
      {u | u.1 ∉ stateViolation A M n ε ∧ (thePar (h := h) A n ε δ).theta ≤ u.2}
    ≤ ENNReal.ofReal (1/16)
  query : ex (fullCore A M n ε δ) (fun u =>
      if u.1 ∉ stateViolation A M n ε ∧ u.2 < (thePar (h := h) A n ε δ).theta
      then (repEsts A M n ε δ x u.1).toOuterMeasure (repBad A M n ε x) else 0)
    ≤ ENNReal.ofReal (1/16)

theorem rep_bad_le_of_core_bounds (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (x : Fin n → Sym) (hc : CoreBounds A M n ε δ x) :
    (repLaw A M n ε δ x).toOuterMeasure (repBad A M n ε x) ≤ ENNReal.ofReal (3 / 16) := by
  let loss := fun s => (repEsts A M n ε δ x s).toOuterMeasure (repBad A M n ε x)
  have h := stopped_loss_split A M.toHMMParams n (thePar (h := h) A n ε δ)
    (schedule A n) Rep.init loss (fun _ => probability_le_one _ _) (stateViolation A M n ε)
  rw [repLaw, PMF.toOuterMeasure_bind_apply]
  refine h.trans ((add_le_add (add_le_add hc.states hc.overflow) hc.query).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

#print axioms rep_bad_le_of_core_bounds

noncomputable def correctedCore (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  oracleRun A M n (thePar (h := h) A n ε δ) (schedule A n) Rep.init

/-- The overflow term in OracleBounds follows from unit sample estimates. -/
theorem oracle_overflow_main (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    (correctedCore A M n ε δ).toOuterMeasure
      {u | (thePar (h := h) A n ε δ).theta ≤ u.1.2}
    ≤ ENNReal.ofReal (1/16) := by
  have hh := hidden_pos M
  have hq : 0 < cardQu A n := by
    unfold cardQu
    rw [Finset.sum_range_succ]
    simp [layer]
  have he0 := he.1
  have hk : 0 < ε/(6+ε) := by positivity
  have hu : 0 < 1-ε/(6+ε) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hlog : 0 < Real.log (16 * (h:ℝ) * (cardQu A n : ℝ)) := by
    apply Real.log_pos
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hq' : (1:ℝ) ≤ cardQu A n := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (cardQu A n : ℝ))]
  refine oracle_overflow_from_rows A M n (thePar (h := h) A n ε δ) hh ?_ ?_ ?_ ?_
    (expected_row A M n _ ⟨hk.le,sub_pos.mp hu⟩)
  · exact add_pos zero_lt_one hk
  · unfold thePar params
    dsimp only
    exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 8) hlog)
  · exact Nat.le_ceil _
#print axioms oracle_overflow_main

/-- An alternative sufficient set of bounds. All three refer to the same
corrected process, so the moment estimates can be applied unconditionally. -/
structure OracleBounds (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) : Prop where
  corrections : (correctedCore A M n ε δ).toOuterMeasure {u | u.2 = false}
    ≤ ENNReal.ofReal (1/16)
  overflow : (correctedCore A M n ε δ).toOuterMeasure
      {u | (thePar (h := h) A n ε δ).theta ≤ u.1.2} ≤ ENNReal.ofReal (1/16)
  query : ex (correctedCore A M n ε δ)
      (fun u => (repEsts A M n ε δ x u.1.1).toOuterMeasure (repBad A M n ε x))
    ≤ ENNReal.ofReal (1/16)

theorem matrix_estimates (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) :
    (matrixLaw A M n (thePar (h := h) A n ε δ) x).map
      (fun v i => combine M.toHMMParams (pref x i) (v i)) =
    (correctedCore A M n ε δ).bind fun ω => repEsts A M n ε δ x ω.1.1 := by
  rw [matrixLaw, PMF.map_bind]
  unfold oracle correctedCore
  congr 1
  funext ω
  unfold repEsts
  simp_rw [estimate_factor]
  exact (ofFnM_map n (fun i => ofFnM h (cellLaw A M.toHMMParams n
    (thePar (h := h) A n ε δ) (pref x i) ω.1.1))
    (fun i => combine M.toHMMParams (pref x i))).symm

structure SamplerMoments (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (x : Fin n → Sym) : Prop where
  states : ∀ l q b, (l,q,b) ∈ checks A n h → 0 < suffixMass A M (n-l) {q} b →
    let par := thePar (h := h) A n ε δ
    MomentWitness (oracle A M n par) n par (suffixMass A M (n-l) {q} b)
      (fun ω => (ω.1.1.node (.mid l q) b).What)
  queries : QueryMoments A M n (thePar (h := h) A n ε δ) x

theorem oracle_bounds_of_moments (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (x : Fin n → Sym) (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hm : SamplerMoments A M n ε δ x) : OracleBounds A M n ε δ x := by
  refine ⟨state_estimates_of_moments A M n ε δ he (hidden_pos M) hm.states,
    oracle_overflow_main A M n ε δ he, ?_⟩
  have hb := query_matrix_bound A M n ε δ x he (hidden_pos M) hm.queries
  have heq := congrArg (fun p : PMF (Fin n → ℝ) => p.toOuterMeasure (repBad A M n ε x))
    (matrix_estimates A M n ε δ x)
  simp only [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_bind_apply] at heq
  exact heq.symm.le.trans hb

#print axioms oracle_bounds_of_moments

theorem rep_bad_le_of_oracle (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (x : Fin n → Sym) (hc : OracleBounds A M n ε δ x) :
    (repLaw A M n ε δ x).toOuterMeasure (repBad A M n ε x) ≤ ENNReal.ofReal (3 / 16) := by
  let loss := fun s => (repEsts A M n ε δ x s).toOuterMeasure (repBad A M n ε x)
  have h := oracle_loss_bound A M n (thePar (h := h) A n ε δ)
    (schedule A n) Rep.init loss (fun _ => probability_le_one _ _)
  rw [repLaw, PMF.toOuterMeasure_bind_apply]
  refine h.trans ((add_le_add (add_le_add hc.corrections hc.overflow) hc.query).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

#print axioms rep_bad_le_of_oracle

theorem rep_bad_empty (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (x : Fin n → Sym) (ha : ¬ (A.lang n).Nonempty) :
    (repLaw A M n ε δ x).toOuterMeasure (repBad A M n ε x) = 0 := by
  have hl : repLaw A M n ε δ x = PMF.pure (fun _ => 0) := by
    have he (s : Rep Q ℝ Sym h) : repEsts A M n ε δ x s = PMF.pure (fun _ => 0) := by
      unfold repEsts
      simp_rw [fun y => estimate_empty A M.toHMMParams n y (thePar (h := h) A n ε δ) s ha]
      exact ofFnM_pure n (fun _ => 0)
    rw [repLaw]
    rw [funext he]
    exact PMF.map_const _ _
  have hzero (w : List Sym) : completionProb A M n w = 0 := by
    have hempty := Set.not_nonempty_iff_eq_empty.mp ha
    simp [completionProb, hempty]
  have hno : (fun _ => 0) ∉ repBad A M n ε x := by
    rintro ⟨l,_,h⟩
    simp [hzero] at h
  rw [hl, ← ex_flag, ex_pure, flag, ite_eq_right hno]

#print axioms rep_bad_empty

/-- **Per-repetition failure bound.** For each repetition `j`,
`P[⋃_{ℓ=1}^{n-1} E_ℓ^j] ≤ P[(C^j)^c] + 1/16 ≤ 3/16`, where the law is that of one
repetition of `precompute` together with that repetition's compute-time coins for every
prefix of the fixed word `x`.

PAPER: sections/99_appendix.tex:636-645 (the first display of the proof of
`thm:prefix-accuracy`), assembling `lem:state-estimates` (P[A^j] ≤ 1/16,
sections/5_proof_sketch.tex:24-27, proof 99_appendix.tex:1674-1748), `lem:sample-overflow`
(sections/99_appendix.tex:1751-1837) and `lem:fixed-sequence-one-core`
(sections/99_appendix.tex:620-630, proof 2068-2181).

The corrected sampler gives three bounds of 1/16. For queries, count only
positive-mass tests at reachable layers. -/
theorem rep_bad_le (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin n → Sym) (hx : 0 < M.prefixProb (List.ofFn x)) :
    (repLaw A M n ε δ x).toOuterMeasure (repBad A M n ε x) ≤ ENNReal.ofReal (3 / 16) := by
  by_cases ha : (A.lang n).Nonempty
  case neg => rw [rep_bad_empty A M n ε δ x ha]; exact zero_le
  apply rep_bad_le_of_oracle
  apply oracle_bounds_of_moments A M n ε δ x hε
  let par := thePar (h := h) A n ε δ
  have he0 := hε.1
  have hk : 0 < ε/(6+ε) := by positivity
  have hu : ε/(6+ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs : 0 < par.ns := by
    have ht := sub_pos.mpr hu
    unfold par thePar params
    dsimp only
    exact Nat.ceil_pos.mpr (by positivity)
  exact ⟨state_witness A M n par ⟨hk.le,hu⟩ hs,query_witness A M n par ⟨hk.le,hu⟩ hs x⟩

#print axioms rep_bad_le

end RepBad

end NFALM.Analysis

/-- **`thm:prefix-accuracy`** (proof-side owner of `NFALM.prefix_accuracy`).

PAPER: sections/5_proof_sketch.tex:68-79; proof sections/99_appendix.tex:632-696.

Proof: `prefixQueryLaw_eq` rewrites the experiment as a pushforward of `n_u` i.i.d.
copies of the per-repetition law `repLaw`; `rep_bad_le` bounds each copy's failure
probability by `3/16`; `iid_majority_bad` and `nu_bound` bound the probability that at
least half of the repetitions fail by `(25/32)^{n_u} ≤ e^{-n_u/8} ≤ δ` (a Chernoff/Markov
bound replacing the paper's Hoeffding citation); off that event, for every prefix, the
terminal clause is exact (`ℓ = n`), the zero-likelihood guard returns `0 = P` (via
`likelihood_eq_prefixProb`), and otherwise a strict majority of the repetition estimates
lies in `(1 ± κ)^{-1} P`, so the lower median does (`median_mem_of_majority`), and
`kappa_interval` gives `(1 ± ε) P`. -/
theorem NFALM.Analysis.prefixAccuracy_of_bound {Sym : Type} [Fintype Sym] [DecidableEq Sym] {Q : Type} [Fintype Q] [LinearOrder Q] (A : NFALM.Constraint Sym Q) {h : ℕ} (M : NFALM.HMM Sym h) (n : ℕ)  (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Sym)
    (hcore : (NFALM.Analysis.repLaw A M n ε δ x).toOuterMeasure
        (NFALM.Analysis.repBad A M n ε x) ≤ ENNReal.ofReal (3 / 16)) : ENNReal.ofReal (1 - δ) ≤ (NFALM.prefixQueryLaw A M n ε δ x).toOuterMeasure {est | ∀ l : Fin n, (1 - ε) * NFALM.completionProb A M n ((List.ofFn x).take (l.val + 1)) ≤ est l ∧ est l ≤ (1 + ε) * NFALM.completionProb A M n ((List.ofFn x).take (l.val + 1))} := by
  classical
  open NFALM.Program NFALM.Analysis in
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hδ0, hδ1⟩ := hδ
  set nu := (thePar (h := h) A n ε δ).nu with hnu
  set B := repBad A M n ε x with hBdef
  have hB : (repLaw A M n ε δ x).toOuterMeasure B ≤ ENNReal.ofReal (3 / 16) :=
    hcore
  set S : Set (Fin nu → Fin n → ℝ) :=
    {E | nu ≤ 2 * (Finset.univ.filter fun j => E j ∈ B).card} with hSdef
  set P := ofFnM nu fun _ => repLaw A M n ε δ x with hPdef
  -- amplification: `P[S] ≤ δ`
  have hS : P.toOuterMeasure S ≤ ENNReal.ofReal δ := by
    have h1 := iid_majority_bad nu (repLaw A M n ε δ x) B (3 / 16) (by norm_num) hB
    have h2 : (1 + 3 * (3 / 16 : ℝ)) ^ nu ≤ δ * 2 ^ nu := nu_bound ⟨hδ0, hδ1⟩
    have h3 : ENNReal.ofReal ((1 + 3 * (3 / 16 : ℝ)) ^ nu) ≤ ENNReal.ofReal δ * 2 ^ nu := by
      refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
      rw [ENNReal.ofReal_mul hδ0.le, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have h4 := h1.trans h3
    exact (ENNReal.mul_le_mul_iff_left (by positivity) (by simp)).mp h4
  rw [prefixQueryLaw_eq, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (MeasureTheory.measure_mono (μ := P.toOuterMeasure) (s := Sᶜ) ?_)
  · -- `1 - δ ≤ 1 - P[S] = P[Sᶜ]`
    have hc := toOuterMeasure_add_compl P S
    have hSfin : P.toOuterMeasure S ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hc ▸ le_self_add)
    rw [ENNReal.eq_sub_of_add_eq hSfin ((add_comm _ _).trans hc),
      ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hS 1
  · -- off the majority-bad event every coordinate is accurate
    intro E hE l
    simp only [Set.mem_compl_iff, hSdef, Set.mem_setOf_eq, not_le] at hE
    beta_reduce
    unfold computeOut
    set y := (List.ofFn x).take (l.val + 1) with hy
    have hcl : 0 ≤ completionProb A M n y := completionProb_nonneg A M n y
    have hlen : y.length = l.val + 1 := by
      simp only [hy, List.length_take, List.length_ofFn]; omega
    by_cases h1 : y.length = n
    · -- terminal clause: exact
      rw [if_pos h1]
      have hc1 : completionProb A M n y =
          (if (A.evalFrom {A.start} y ∩ A.accept).Nonempty then 1 else 0) := by
        unfold completionProb
        rw [if_pos h1]
        by_cases hne : (A.evalFrom {A.start} y ∩ A.accept).Nonempty
        · rw [if_pos hne, Set.indicator_of_mem (show y ∈ A.lang n from ⟨h1, hne⟩)]; rfl
        · rw [if_neg hne, Set.indicator_of_notMem (fun hm => hne hm.2)]
      rw [← hc1]
      constructor <;> nlinarith
    · rw [if_neg h1]
      by_cases h2 : likelihood M.toHMMParams y = 0
      · -- zero-likelihood guard: `P = 0`
        rw [if_pos h2]
        have hc0 : completionProb A M n y = 0 := by
          unfold completionProb
          rw [if_neg h1, if_pos ((likelihood_eq_prefixProb M.toHMMParams y).symm.trans h2)]
        rw [hc0]; simp
      · rw [if_neg h2]
        have hl : l.val + 1 < n := by have := l.isLt; omega
        set lo := completionProb A M n y / (1 + ε / (6 + ε))
        set hi := completionProb A M n y / (1 - ε / (6 + ε))
        have hsub : (Finset.univ.filter fun j => E j ∉ B) ⊆
            Finset.univ.filter fun j => lo ≤ E j l ∧ E j l ≤ hi := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hcon
          exact hj ⟨l, hl, hcon⟩
        have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin nu)))
          (fun j => E j ∈ B)
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        have hle := Finset.card_le_card hsub
        have hmaj : (List.ofFn fun j => E j l).length <
            2 * (List.ofFn fun j => E j l).countP (fun z => decide (lo ≤ z ∧ z ≤ hi)) := by
          rw [List.length_ofFn, countP_ofFn_eq_card nu (fun j => E j l) (fun z => lo ≤ z ∧ z ≤ hi)]
          omega
        have hmed := median_mem_of_majority _ lo hi hmaj
        exact kappa_interval ⟨hε0, hε1⟩ hcl hmed.1 hmed.2


namespace NFALM.Analysis
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

/-- For a one-token word the sole query is terminal, so no repetition can fail. -/
theorem repBad_one (A : Constraint Sym Q) (M : HMM Sym h) (ε : ℝ) (x : Fin 1 → Sym) :
    repBad A M 1 ε x = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨l, hl, _⟩
  omega

/-- The first theorem at length one, independent of all sampling bounds. -/
theorem prefixAccuracy_one (A : Constraint Sym Q) (M : HMM Sym h)
    (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin 1 → Sym) :
    ENNReal.ofReal (1 - δ) ≤ (prefixQueryLaw A M 1 ε δ x).toOuterMeasure
      {est | ∀ l : Fin 1,
        (1 - ε) * completionProb A M 1 ((List.ofFn x).take (l.val + 1)) ≤ est l ∧
        est l ≤ (1 + ε) * completionProb A M 1 ((List.ofFn x).take (l.val + 1))} := by
  apply prefixAccuracy_of_bound A M 1 ε hε δ hδ x
  rw [repBad_one]
  simp

end NFALM.Analysis

/-- When the target language is empty, all the prefix estimates are zero. -/
theorem NFALM.Analysis.prefixAccuracy_empty {Sym : Type} [Fintype Sym] [DecidableEq Sym] {Q : Type} [Fintype Q] [LinearOrder Q] (A : NFALM.Constraint Sym Q) {h : ℕ} (M : NFALM.HMM Sym h) (n : ℕ) (ha : ¬ (A.lang n).Nonempty) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Sym)  : ENNReal.ofReal (1 - δ) ≤ (NFALM.prefixQueryLaw A M n ε δ x).toOuterMeasure {est | ∀ l : Fin n, (1 - ε) * NFALM.completionProb A M n ((List.ofFn x).take (l.val + 1)) ≤ est l ∧ est l ≤ (1 + ε) * NFALM.completionProb A M n ((List.ofFn x).take (l.val + 1))} := by
  apply NFALM.Analysis.prefixAccuracy_of_bound A M n ε hε δ hδ x
  rw [NFALM.Analysis.rep_bad_empty A M n ε δ x ha]
  exact zero_le

#print axioms NFALM.Analysis.prefixAccuracy_empty

/-- Assemble the exact terminal case and the nonterminal core bound. -/
theorem NFALM.Analysis.prefixAccuracy (hprior : NFALM.Prior) {Sym : Type} [Fintype Sym] [DecidableEq Sym] {Q : Type} [Fintype Q] [LinearOrder Q] (A : NFALM.Constraint Sym Q) {h : ℕ} (M : NFALM.HMM Sym h) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Sym) (hx : 0 < M.prefixProb (List.ofFn x)) : ENNReal.ofReal (1 - δ) ≤ (NFALM.prefixQueryLaw A M n ε δ x).toOuterMeasure {est | ∀ l : Fin n, (1 - ε) * NFALM.completionProb A M n ((List.ofFn x).take (l.val + 1)) ≤ est l ∧ est l ≤ (1 + ε) * NFALM.completionProb A M n ((List.ofFn x).take (l.val + 1))} := by
  by_cases hn1 : n = 1
  · subst n
    exact NFALM.Analysis.prefixAccuracy_one A M ε hε δ hδ x
  exact NFALM.Analysis.prefixAccuracy_of_bound A M n ε hε δ hδ x
    (NFALM.Analysis.rep_bad_le A M n (by omega) ε hε δ hδ x hx)

#print axioms NFALM.Analysis.prefixAccuracy_of_bound
#print axioms NFALM.Analysis.prefixAccuracy_one

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · assembled · `prefixAccuracy` closed on top of open child `rep_bad_le`; law reorganisation, Chernoff/Markov amplification, median, κ→ε and forward-algorithm lemmas proved
-/
#print axioms NFALM.Analysis.prefixAccuracy
