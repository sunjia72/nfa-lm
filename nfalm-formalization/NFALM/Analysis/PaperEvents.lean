import NFALM.Analysis.Integrated

/-! Paper events on the uninterrupted sampler. A correction is made exactly
when a stored rate would be outside its target interval. The schedule visits
each product state once, so the final rates record all these tests. We retain
the law on the event of no correction, before any loss bounds are taken. -/
namespace NFALM.Analysis
open Program Interface
open scoped Classical ENNReal
noncomputable section

private def agree {α : Type} (p : PMF α) (q : Monitored α) (E : α → Prop) :=
  ∀ f : α → ℝ≥0∞, ex p (fun a => if E a then f a else 0) =
    ex q (fun u => if u.2 then f u.1 else 0)

private theorem agree_bind {α β : Type} {p : PMF α} {q : Monitored α} {E : α → Prop}
    {g : α → PMF β} {k : α → Monitored β} {F : α → β → Prop} {J : β → Prop}
    (hp : agree p q E) (hg : ∀ a, agree (g a) (k a) (F a))
    (hj : ∀ a b, b ∈ (g a).support → (J b ↔ E a ∧ F a b)) :
    agree (p.bind g) (chain q k) J := by
  intro f
  rw [chain,ex_bind,ex_bind]
  refine Eq.trans ?_ ((hp (fun a => ex (g a) (fun b => if F a b then f b else 0))).trans ?_)
  · apply ex_support_congr
    intro a _
    by_cases he : E a
    · simp only [he,ite_true]
      apply ex_support_congr
      exact fun b hb => by simp only [hj a b hb,he,true_and]
    · simp only [he,ite_false]
      refine Eq.trans ?_ (ex_constant (g a) 0)
      apply ex_support_congr
      exact fun b hb => by simp [hj a b hb,he]
  · apply ex_support_congr
    rintro ⟨a,b⟩ _
    rw [ex_map]
    cases b
    · simp
    · simpa using (hg a f)

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

private def runLabels (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (bs : List (Option (Fin h))) (s : Rep Q ℝ Sym h) :=
  bs.foldlM (fun r b =>
    (updateNode pmfRandom A M.toHMMParams n par l q r b).bind fun d =>
      PMF.pure (writeRow l q b r d)) s

private theorem runLabels_cons (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (l : ℕ) (q : Q) (bs : List (Option (Fin h))) (s : Rep Q ℝ Sym h)
    (b : Option (Fin h)) :
    runLabels A M n par l q (b :: bs) s =
      (updateNode pmfRandom A M.toHMMParams n par l q s b).bind fun d =>
        runLabels A M n par l q bs (writeRow l q b s d) := by
  unfold runLabels
  rw [List.foldlM_cons,pmf_bind_eq,PMF.bind_bind]
  simp only [PMF.pure_bind]

private theorem label_preserved (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (l : ℕ) (q : Q) (bs : List (Option (Fin h)))
    (s t : Rep Q ℝ Sym h) (ht : t ∈ (runLabels A M n par l q bs s).support)
    (b : Option (Fin h)) (hb : b ∉ bs) :
    t.node (.mid l q) b = s.node (.mid l q) b := by
  induction bs generalizing s with
  | nil =>
    change t ∈ (PMF.pure s).support at ht
    simp at ht
    subst t
    rfl
  | cons c cs ih =>
    rw [runLabels_cons,PMF.mem_support_bind_iff] at ht
    obtain ⟨d,_,hd⟩ := ht
    simp only [List.mem_cons,not_or] at hb
    rw [ih _ hd hb.2]
    simp [writeRow,hb.1]

private def rowGood (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (bs : List (Option (Fin h))) (s : Rep Q ℝ Sym h) :=
  ∀ b ∈ bs, nodeOK A M n par l q b (s.node (.mid l q) b)

private theorem agree_labels (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (l : ℕ) (q : Q) (bs : List (Option (Fin h))) (s : Rep Q ℝ Sym h)
    (hn : bs.Nodup) :
    agree (runLabels A M n par l q bs s) (oracleLabels A M n par l q bs s)
      (rowGood A M n par l q bs) := by
  induction bs generalizing s with
  | nil =>
    intro f
    simp [runLabels,pmf_pure_eq,oracleLabels,pass,ex_pure,rowGood]
  | cons b bs ih =>
    obtain ⟨hb,hn⟩ := List.nodup_cons.mp hn
    rw [runLabels_cons,oracleLabels]
    refine agree_bind (E := nodeOK A M n par l q b) (F := fun _ => rowGood A M n par l q bs)
      (oracle_node_coupling A M n par l q s b) (fun _ => ih _ hn) ?_
    intro d t ht
    have he : t.node (.mid l q) b = d := by
      rw [label_preserved A M n par l q bs _ _ ht b hb]
      simp [writeRow]
    simp [rowGood,he]

private theorem agree_map {α β : Type} {p : PMF α} {q : Monitored α}
    {E : α → Prop} {J : β → Prop} (r : α → β) (hp : agree p q E)
    (hj : ∀ a, J (r a) ↔ E a) :
    agree (p.map r) (chain q (fun a => pass (r a))) J := by
  intro f
  rw [ex_map, chain,ex_bind]
  simp only [hj]
  refine (hp (fun a => f (r a))).trans ?_
  apply ex_support_congr
  rintro ⟨a,b⟩ _
  simp [pass,ex_map,ex_pure]

private theorem row_preserved (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (v : Rep Q ℝ Sym h × ℕ) (hv : v ∈ (uninterrupted A M.toHMMParams n par xs s).support)
    (l : ℕ) (q : Q) (hn : (l,q) ∉ xs) (b : Option (Fin h)) :
    v.1.node (.mid l q) b = s.node (.mid l q) b := by
  induction xs generalizing s v with
  | nil =>
    simp [uninterrupted] at hv
    subst v; rfl
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    rw [uninterrupted,PMF.mem_support_bind_iff] at hv
    obtain ⟨w,hw,hv⟩ := hv
    rw [PMF.mem_support_map_iff] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    simp only [List.mem_cons,not_or] at hn
    have hne : UState.mid l q ≠ .mid k t := by simpa using hn.1
    exact (ih w u hu hn.2).trans (estimate_local A M.toHMMParams n k t par s w hw _ hne b).symm

private def rowsGood (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (xs : List (ℕ × Q)) (v : Rep Q ℝ Sym h × ℕ) :=
  ∀ x ∈ xs, rowGood A M n par x.1 x.2 (labels h x.1) v.1

private theorem agree_rows (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (hn : xs.Nodup) :
    agree (uninterrupted A M.toHMMParams n par xs s)
      (oracleRun A M n par xs s) (rowsGood A M n par xs) := by
  induction xs generalizing s with
  | nil =>
    intro f
    simp [uninterrupted,oracleRun,pass,ex_pure,rowsGood]
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    rw [uninterrupted,oracleRun]
    have hb : (labels h l).Nodup := by
      unfold labels
      split
      · simp
      · exact List.Nodup.map (fun _ _ h => Option.some.inj h) (List.nodup_finRange _)
    refine agree_bind (E := rowGood A M n par l q (labels h l))
      (F := fun _ => rowsGood A M n par xs)
      (agree_labels A M n par l q _ s hb) (fun t => agree_map _ (ih t hn) (fun _ => Iff.rfl)) ?_
    intro t v hv
    rw [PMF.mem_support_map_iff] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    simp only [rowsGood,List.forall_mem_cons]
    exact and_congr (by simp only [rowGood,row_preserved A M n par xs t u hu l q hx]) Iff.rfl

theorem uninterrupted_restriction (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (f : Rep Q ℝ Sym h × ℕ → ℝ≥0∞) :
    ex (fullCore A M n ε δ) (fun u => if u.1 ∉ stateViolation A M n ε then f u else 0) =
      ex (correctedCore A M n ε δ) (fun v => if v.2 then f v.1 else 0) := by
  let p := thePar (h := h) A n ε δ
  refine Eq.trans ?_ (agree_rows A M n p _ Rep.init (schedule_unique A n) f)
  apply ex_support_congr
  intro u _
  have he : rowsGood A M n p (schedule A n) u ↔ u.1 ∉ stateViolation A M n ε := by
    constructor
    · rintro hgood ⟨l,hl,q,hq,b,hb,hw,hbad⟩
      exact hbad (hgood (l,q) ((mem_schedule_iff A n l q).mpr ⟨hl,hq⟩) b hb
        ((edges_iff_mass A M n l hl q b).mpr hw))
    · rintro hgood ⟨l,q⟩ hx b hb hE
      obtain ⟨hl,hq⟩ := (mem_schedule_iff A n l q).mp hx
      by_contra hbad
      exact hgood ⟨l,hl,q,hq,b,hb,(edges_iff_mass A M n l hl q b).mp hE,hbad⟩
  simp only [he]

theorem violation_eq_correction (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (ε δ : ℝ) :
    (fullCore A M n ε δ).toOuterMeasure {u | u.1 ∈ stateViolation A M n ε} =
      (correctedCore A M n ε δ).toOuterMeasure {u | u.2 = false} := by
  let P := fullCore A M n ε δ
  let D := correctedCore A M n ε δ
  let G := {u : Rep Q ℝ Sym h × ℕ | u.1 ∉ stateViolation A M n ε}
  let H := {u : CorrectedOutcome Q Sym h | u.2 = true}
  have hg : P.toOuterMeasure G = D.toOuterMeasure H := by
    rw [← ex_flag, ← ex_flag]
    refine Eq.trans ?_ ((uninterrupted_restriction A M n ε δ (fun _ => 1)).trans ?_)
    · apply ex_support_congr
      intro u _
      by_cases h : u.1 ∈ stateViolation A M n ε <;> simp [G,flag,h]
    · apply ex_support_congr
      intro v _
      cases hv : v.2 <;> simp [H,flag,hv]
  have hp := toOuterMeasure_add_compl P G
  rw [hg] at hp
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (probability_le_one D H)
  have h := (ENNReal.add_right_inj hfin).mp (hp.trans (toOuterMeasure_add_compl D H).symm)
  simpa [P,D,G,H,Set.compl_ofPred] using h

/-- Restricted losses vanish on all ordinary runs with a violation or
overflow. They are bounded by the unconditioned loss on the corrected run. -/
theorem restricted_loss_le (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (ε δ : ℝ) (loss : Rep Q ℝ Sym h → ℝ≥0∞) :
    ex (fullCore A M n ε δ) (fun u =>
      if u.1 ∉ stateViolation A M n ε ∧ u.2 < (thePar (h := h) A n ε δ).theta
      then loss u.1 else 0) ≤ ex (correctedCore A M n ε δ) (fun v => loss v.1.1) := by
  let f := fun u : Rep Q ℝ Sym h × ℕ =>
    if u.2 < (thePar (h := h) A n ε δ).theta then loss u.1 else 0
  refine le_trans ?_ ((uninterrupted_restriction A M n ε δ f).le.trans ?_)
  · apply ex_mono
    intro u
    by_cases h : u.1 ∈ stateViolation A M n ε <;> simp [h,f]
  · apply ex_mono
    intro v
    unfold f
    split_ifs <;> simp

variable [Fintype Q]

/-- Lemmas 1, 2 and 4, on the ordinary uninterrupted repetition. The estimate
for Lemma 4 includes the intersection with C, giving the paper's 1/16. -/
theorem paper_core_bounds (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (x : Fin n → Sym) :
    CoreBounds A M n ε δ x := by
  let par := thePar (h := h) A n ε δ
  have he0 := he.1
  have hk : 0 < ε/(6+ε) := by positivity
  have hu : ε/(6+ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs : 0 < par.ns := by
    have ht := sub_pos.mpr hu
    unfold par thePar params
    dsimp only
    exact Nat.ceil_pos.mpr (by positivity)
  have hc := oracle_bounds_of_moments A M n ε δ x he
    ⟨state_witness A M n par ⟨hk.le,hu⟩ hs,query_witness A M n par ⟨hk.le,hu⟩ hs x⟩
  refine ⟨(violation_eq_correction A M n ε δ).le.trans hc.corrections,?_,?_⟩
  · let E := {u : Rep Q ℝ Sym h × ℕ | par.theta ≤ u.2}
    rw [← ex_flag]
    refine le_trans ?_ ((uninterrupted_restriction A M n ε δ (flag E)).le.trans ?_)
    · apply ex_mono
      intro u
      by_cases h : u.1 ∈ stateViolation A M n ε <;> simp [h,E,par,flag]
      split_ifs <;> simp_all
    · refine le_trans ?_ hc.overflow
      rw [← ex_flag]
      apply ex_mono
      intro u
      cases hu : u.2 <;> simp [E,par,flag]
  · exact (restricted_loss_le A M n ε δ
      (fun s => (repEsts A M n ε δ x s).toOuterMeasure (repBad A M n ε x))).trans hc.query

#print axioms paper_core_bounds

omit [Fintype Q] in
private theorem final_le_peak (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (xs : List (ℕ × Q)) (s : Rep Q ℝ Sym h) (hn : xs ≠ [])
    (u : Rep Q ℝ Sym h × ℕ) (hu : u ∈ (uninterrupted A M.toHMMParams n par xs s).support) :
    total A n par u.1 ≤ u.2 := by
  induction xs generalizing s u with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [uninterrupted,PMF.mem_support_bind_iff] at hu
    obtain ⟨w,_,hu⟩ := hu
    rw [PMF.mem_support_map_iff] at hu
    obtain ⟨v,hv,rfl⟩ := hu
    by_cases he : xs = []
    · subst xs
      simp [uninterrupted] at hv
      subst v
      exact le_max_left _ _
    · exact le_trans (ih w he v hv) (le_max_right _ _)

omit [Fintype Q] in
/-- Event B is stated in terms of final storage in the paper. In the
uninterrupted experiment the last update attains the maximum. -/
theorem fullCore_peak_eq_total (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (hn : 0 < n) (ε δ : ℝ) (u : Rep Q ℝ Sym h × ℕ)
    (hu : u ∈ (fullCore A M n ε δ).support) :
    u.2 = total A n (thePar (h := h) A n ε δ) u.1 := by
  let p := thePar (h := h) A n ε δ
  have hmem : (0,A.start) ∈ schedule A n := (mem_schedule_iff A n 0 _).mpr
    ⟨hn,by simp [layerStates]⟩
  exact le_antisymm (peak_schedule A M.toHMMParams n p u hu)
    (final_le_peak A M n p _ Rep.init (List.ne_nil_of_mem hmem) u hu)

private theorem word_exists (M : HMM Sym h) (n : ℕ) : Nonempty (Fin n → Sym) := by
  have hh := hidden_pos M
  have he := M.emit_sum ⟨0,hh⟩
  by_cases hs : Nonempty Sym
  · obtain ⟨a⟩ := hs
    exact ⟨fun _ => a⟩
  · have := not_nonempty_iff.mp hs
    simp at he

/-- Paper event C from the uninterrupted rates and final sample count. -/
def paperGood (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ)
    (s : Rep Q ℝ Sym h) :=
  s ∉ stateViolation A M n ε ∧
    total A n (thePar (h := h) A n ε δ) s < (thePar (h := h) A n ε δ).theta

/-- Preserve both C and the query table in the same experiment. -/
def fullTable (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) :=
  (fullCore A M n ε δ).bind fun u =>
    (tableDraw A M n (thePar (h := h) A n ε δ) u.1).map fun t => (u.1,t)

/-- A split of the complement of the good event, with no independence
assumption between the stored state and the online error. -/
theorem paper_table_bound (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (bad : Set (Table Sym n))
    (hb : (idealCore A M n (thePar (h := h) A n ε δ)).toOuterMeasure bad ≤ ENNReal.ofReal (1/16)) :
    (fullTable A M n ε δ).toOuterMeasure
      {v | ¬ paperGood A M n ε δ v.1 ∨ v.2 ∈ bad} ≤ ENNReal.ofReal (3/16) := by
  let par := thePar (h := h) A n ε δ
  obtain ⟨x⟩ := word_exists M n
  have hc := paper_core_bounds A M n ε δ he x
  let loss := fun s => (tableDraw A M n par s).toOuterMeasure bad
  rw [idealCore,PMF.toOuterMeasure_bind_apply] at hb
  have hd := (restricted_loss_le A M n ε δ loss).trans hb
  refine le_trans ?_ ((add_le_add (add_le_add hc.states hc.overflow) hd).trans_eq ?_)
  · rw [← ex_flag,fullTable,ex_bind,← ex_flag,← ex_flag,← ex_add,← ex_add]
    exact le_of_eq (ex_support_congr _ (by
      intro u hu
      rw [ex_map]
      have hp := fullCore_peak_eq_total A M n hn ε δ u hu
      have hg : paperGood A M n ε δ u.1 ↔
          u.1 ∉ stateViolation A M n ε ∧ u.2 < par.theta := by rw [hp]; rfl
      by_cases hs : u.1 ∈ stateViolation A M n ε
      · simp [flag,hg,hs]
      · by_cases hθ : par.theta ≤ u.2
        · simp [flag,hg,hs,par,not_lt_of_ge hθ,show (thePar (h := h) A n ε δ).theta ≤ u.2 from hθ]
        · have hl := lt_of_not_ge hθ
          change ¬ (thePar (h := h) A n ε δ).theta ≤ u.2 at hθ
          change u.2 < (thePar (h := h) A n ε δ).theta at hl
          simp [flag,hg,hs,par,hθ,hl]
          exact ex_flag _ bad))
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Lemma 3 including the good precomputation event C. The kernel can
be any fixed reference law, including the exact constrained generator. -/
theorem paper_integrated_one_core (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (p : Kernel Sym) :
    (fullTable A M n ε δ).toOuterMeasure
      {v | ¬ paperGood A M n ε δ v.1 ∨
        2*n*(ε/(6+ε))^2 < integrated p (tableRatio A M n v.2) (fun z => z^2) n}
      ≤ ENNReal.ofReal (3/16) := by
  let par := thePar (h := h) A n ε δ
  refine paper_table_bound A M n hn ε δ he
    {t | 2*n*(ε/(6+ε))^2 < integrated p (tableRatio A M n t) (fun z => z^2) n} ?_
  have he0 := he.1
  have hk : 0 < ε/(6+ε) := by positivity
  have hu : ε/(6+ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1 := sub_pos.mpr hu
  have hh := hidden_pos M
  have hq : 0 < cardQu A n := by
    unfold cardQu
    rw [Finset.sum_range_succ]
    simp [layer]
  have hlog : 0 < Real.log (16 * (h:ℝ) * (cardQu A n : ℝ)) := by
    apply Real.log_pos
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hq' : (1:ℝ) ≤ cardQu A n := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (cardQu A n : ℝ))]
  have ht : 0 < par.nt := Nat.ceil_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 8) hlog)
  have hs : 0 < par.ns := by
    unfold par thePar params
    dsimp only
    exact Nat.ceil_pos.mpr (by positivity)
  exact integrated_bad _ p (tableRatio A M n) n hn _ hk
    (table_mse A M n par ⟨hk,hu⟩ ht (Nat.le_ceil _))

#print axioms fullCore_peak_eq_total
#print axioms paper_integrated_one_core

/-- Lemma 1 on the rates stored by the unrestricted ordinary sampler. -/
theorem paper_state_estimates (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    (fullCore A M n ε δ).toOuterMeasure {u | u.1 ∈ stateViolation A M n ε}
      ≤ ENNReal.ofReal (1/16) := by
  obtain ⟨x⟩ := word_exists M n
  exact (paper_core_bounds A M n ε δ he x).states

/-- Lemma 2 with overflow measured at the end of the uninterrupted run. -/
theorem paper_sample_overflow (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    let par := thePar (h := h) A n ε δ
    (fullCore A M n ε δ).toOuterMeasure
      {u | par.theta ≤ total A n par u.1 ∧ u.1 ∉ stateViolation A M n ε}
      ≤ ENNReal.ofReal (1/16) := by
  intro par
  obtain ⟨x⟩ := word_exists M n
  refine le_trans (pmf_mono_support _ ?_) (paper_core_bounds A M n ε δ he x).overflow
  rintro u hu ⟨ht,hg⟩
  exact ⟨hg,ht.trans_eq (fullCore_peak_eq_total A M n hn ε δ u hu).symm⟩

/-- Expose a single repetition with both guards of compute. In particular,
the terminal indicator takes precedence even for a zero-likelihood word. -/
def singleScores (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (x : Fin n → Sym) (t : Fin n → ℝ) :=
  fun i : Fin n => computeOut A M.toHMMParams n ((List.ofFn x).take (i.val+1)) [t i]

omit [DecidableEq Sym] [Fintype Q] in
private theorem bad_of_bad_guarded (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (ε : ℝ) (x : Fin n → Sym) (t : Fin n → ℝ) :
    singleScores A M n x t ∈ repBad A M n ε x → t ∈ repBad A M n ε x := by
  rintro ⟨i,hi,hbad⟩
  refine ⟨i,hi,?_⟩
  let y := (List.ofFn x).take (i.val+1)
  have hl : y.length ≠ n := by simp [y,hi.ne]
  by_cases hz : M.prefixProb y = 0
  · have he : completionProb A M n y = 0 := by simp [completionProb,hl,hz]
    have ht : singleScores A M n x t i = 0 := by
      change computeOut A M.toHMMParams n y [t i] = _
      simp [computeOut,hl,likelihood_eq_prefixProb,hz]
    exact (hbad (by rw [ht,he]; simp)).elim
  · have ht : singleScores A M n x t i = t i := by
      change computeOut A M.toHMMParams n y [t i] = _
      rw [computeOut,ite_eq_right hl,likelihood_eq_prefixProb,ite_eq_right hz]
      simp [median,List.getD]
    rwa [ht] at hbad

/-- A fixed path with fresh query coins for its nonempty prefixes. -/
def fullQueries (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (ε δ : ℝ) (x : Fin n → Sym) :=
  (fullCore A M n ε δ).bind fun u =>
    (repEsts A M n ε δ x u.1).map fun t => (u.1,singleScores A M n x t)

/-- Lemma 4. The joint event includes C and the union over all nonterminal
prefixes. The guards permit any fixed word, including those of positive
HMM likelihood required by the paper. -/
theorem paper_fixed_sequence_one_core (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (hn : 0 < n) (ε δ : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) (x : Fin n → Sym) :
    (fullQueries A M n ε δ x).toOuterMeasure
      {v | paperGood A M n ε δ v.1 ∧ v.2 ∈ repBad A M n ε x}
      ≤ ENNReal.ofReal (1/16) := by
  refine le_trans ?_ (paper_core_bounds A M n ε δ he x).query
  rw [← ex_flag,fullQueries,ex_bind]
  let loss := fun u : Rep Q ℝ Sym h × ℕ =>
    if paperGood A M n ε δ u.1 then (repEsts A M n ε δ x u.1).toOuterMeasure (repBad A M n ε x)
    else 0
  refine le_trans (b := ex (fullCore A M n ε δ) loss) ?_ ?_
  · apply ex_mono
    intro u
    rw [ex_map]
    by_cases hg : paperGood A M n ε δ u.1
    · unfold loss
      rw [ite_eq_left hg, ← ex_flag]
      apply ex_mono
      intro t
      by_cases ht : singleScores A M n x t ∈ repBad A M n ε x
      · simp [flag,hg,ht,bad_of_bad_guarded A M n ε x t ht]
      · simp [flag,hg,ht]
    · simp [flag,hg,loss]
  · apply le_of_eq
    apply ex_support_congr
    intro u hu
    rw [fullCore_peak_eq_total A M n hn ε δ u hu]
    by_cases hg : paperGood A M n ε δ u.1
    · unfold loss
      rw [ite_eq_left hg]
      unfold paperGood at hg
      rw [ite_eq_left hg]
    · unfold loss
      rw [ite_eq_right hg]
      unfold paperGood at hg
      rw [ite_eq_right hg]

#print axioms paper_state_estimates
#print axioms paper_sample_overflow
#print axioms paper_fixed_sequence_one_core
end
end NFALM.Analysis
