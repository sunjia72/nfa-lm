import NFALM.Analysis.Oracle

/-! Composition of the single-node coupling along the full unrolled schedule.
The Boolean in a monitored law records that no correction has occurred.
The second process keeps sampling after a correction, as in the appendix. -/
namespace NFALM.Analysis
open Program
open scoped Classical ENNReal
noncomputable section
variable {α β : Type}

abbrev Monitored (α : Type) := PMF (α × Bool)

def watch (f : α → ℝ≥0∞) (out : α × Bool) : ℝ≥0∞ := if out.2 then f out.1 else 1

def guardedBy (p : PMF α) (q : Monitored α) : Prop :=
  ∀ f : α → ℝ≥0∞, (∀ a, f a ≤ 1) → ex p f ≤ ex q (watch f)

def pass (a : α) : Monitored α := PMF.pure (a,true)

def chain (q : Monitored α) (k : α → Monitored β) : Monitored β :=
  q.bind fun x => (k x.1).map fun y => (y.1, x.2 && y.2)

theorem guarded_pass (a : α) : guardedBy (PMF.pure a) (pass a) := by
  intro f _
  simp [pass, ex_pure, watch]

theorem guarded_bind {p : PMF α} {q : Monitored α} {f : α → PMF β} {g : α → Monitored β}
    (h : guardedBy p q) (k : ∀ x, guardedBy (f x) (g x)) :
    guardedBy (p.bind f) (chain q g) := by
  intro loss hl
  rw [chain, ex_bind, ex_bind]
  have h1 (x : α) : ex (f x) loss ≤ 1 :=
    (ex_mono _ (g := fun _ => 1) hl).trans_eq (ex_constant _ _)
  refine (h _ h1).trans ?_
  apply ex_mono
  rintro ⟨x,b⟩
  rw [ex_map]
  cases b
  · simp [watch]
  · have hk := k x loss hl
    unfold watch at hk ⊢
    simpa using hk

theorem watch_eq (q : Monitored α) (f : α → ℝ≥0∞) :
    ex q (watch f) = q.toOuterMeasure {x | x.2 = false} +
      ex q (fun x => if x.2 then f x.1 else 0) := by
  rw [← ex_flag, ← ex_add]
  congr 1
  funext x
  rcases x with ⟨a,b⟩
  cases b <;> simp [watch, flag]

theorem guarded_of_restricted {p : PMF α} {q : Monitored α} {E : α → Prop}
    [DecidablePred E]
    (hr : ∀ f : α → ℝ≥0∞, ex p (fun x => if E x then f x else 0) =
      ex q (fun u => if u.2 then f u.1 else 0)) : guardedBy p q := by
  intro f hf
  have he : p.toOuterMeasure {x | E x} = q.toOuterMeasure {x | x.2 = true} := by
    rw [← ex_flag, ← ex_flag]
    refine Eq.trans ?_ ((hr (fun _ => 1)).trans ?_)
    · exact ex_support_congr p fun x _ => by by_cases hx : E x <;> simp [flag,hx]
    · exact ex_support_congr q fun x _ => by cases x with | mk a b => cases b <;> simp [flag]
  have he' : p.toOuterMeasure {x | ¬ E x} = q.toOuterMeasure {x | x.2 = false} := by
    have hp := toOuterMeasure_add_compl p {x | E x}
    have hq := toOuterMeasure_add_compl q {x | x.2 = true}
    rw [he] at hp
    have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (probability_le_one q {x | x.2 = true})
    have h := ENNReal.add_right_inj hfin |>.mp (hp.trans hq.symm)
    simpa [Set.compl_ofPred] using h
  rw [watch_eq, ← he', ← hr, ← ex_flag, ← ex_add]
  apply ex_mono
  intro x
  by_cases hx : E x <;> simp [flag,hx,hf]

variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

theorem guarded_node (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) (b : Option (Fin h)) :
    guardedBy (updateNode pmfRandom A M.toHMMParams n par l q s b)
      (oracleNode A M n par l q s b) :=
  guarded_of_restricted (E := nodeOK A M n par l q b) (oracle_node_coupling A M n par l q s b)

def writeRow (l : ℕ) (q : Q) (b : Option (Fin h)) (s : Rep Q ℝ Sym h)
    (d : Node ℝ Sym h) : Rep Q ℝ Sym h :=
  {s with node := fun u c => if u = .mid l q ∧ c = b then d else s.node u c}

def oracleLabels (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) : List (Option (Fin h)) → Rep Q ℝ Sym h → Monitored (Rep Q ℝ Sym h)
  | [], s => pass s
  | b :: bs, s => chain (oracleNode A M n par l q s b)
      fun d => oracleLabels A M n par l q bs (writeRow l q b s d)

theorem guarded_row (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ)
    (l : ℕ) (q : Q) (s : Rep Q ℝ Sym h) :
    guardedBy (estimateAndSample pmfRandom A M.toHMMParams n par l q s)
      (oracleLabels A M n par l q (labels h l) s) := by
  unfold estimateAndSample
  generalize labels h l = bs
  induction bs generalizing s with
  | nil => exact guarded_pass _
  | cons b bs ih =>
    rw [List.foldlM_cons, oracleLabels]
    simp only [pmf_bind_eq, pmf_pure_eq, PMF.bind_bind, PMF.pure_bind]
    apply guarded_bind (guarded_node A M n par l q s b)
    exact fun d => ih (writeRow l q b s d)

def oracleRun (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (par : Params ℝ) :
    List (ℕ × Q) → Rep Q ℝ Sym h → Monitored (Rep Q ℝ Sym h × ℕ)
  | [], s => pass (s,0)
  | (l,q) :: tail, s => chain (oracleLabels A M n par l q (labels h l) s) fun t =>
      chain (oracleRun A M n par tail t) fun u => pass (u.1, max (total A n par t) u.2)

theorem guarded_uninterrupted (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h) :
    guardedBy (uninterrupted A M.toHMMParams n par todo s) (oracleRun A M n par todo s) := by
  induction todo generalizing s with
  | nil => exact guarded_pass _
  | cons x tail ih =>
    obtain ⟨l,q⟩ := x
    rw [uninterrupted, oracleRun]
    apply guarded_bind (guarded_row A M n par l q s)
    intro t
    rw [map_eq_bind]
    apply guarded_bind (ih t)
    exact fun _ => guarded_pass _

/-- Direct comparison of the executable repetition with the corrected law.
Each failure mode can now be bounded on the same probability space. -/
theorem oracle_loss_bound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (loss : Rep Q ℝ Sym h → ℝ≥0∞) (hl : ∀ t, loss t ≤ 1) :
    let P := oracleRun A M n par todo s
    ex (runRep pmfRandom A M.toHMMParams n par todo s) loss ≤
      P.toOuterMeasure {u | u.2 = false} +
      P.toOuterMeasure {u | par.theta ≤ u.1.2} +
      ex P (fun u => loss u.1.1) := by
  intro P
  refine (stopped_loss_le A M.toHMMParams n par todo s loss hl).trans ?_
  refine (guarded_uninterrupted A M n par todo s _
    (fun u => by split <;> simp [hl])).trans ?_
  rw [← ex_flag, ← ex_flag, ← ex_add, ← ex_add]
  apply ex_mono
  rintro ⟨⟨r,k⟩,b⟩
  cases b <;> by_cases hk : par.theta ≤ k <;> simp [watch, flag, hk]
  exact le_trans le_self_add le_self_add

#print axioms oracle_loss_bound
end
end NFALM.Analysis
