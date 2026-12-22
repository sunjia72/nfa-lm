import NFALM.Analysis.Coupling
import NFALM.Analysis.Overflow

namespace NFALM.Analysis
open Program Interface
open scoped ENNReal
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

theorem chain_support {α β : Type} {q : Monitored α} {k : α → Monitored β}
    {u : β × Bool} (hu : u ∈ (chain q k).support) :
    ∃ x ∈ q.support, ∃ y ∈ (k x.1).support, u = (y.1, x.2 && y.2) := by
  rw [chain, PMF.mem_support_bind_iff] at hu
  obtain ⟨x,hx,hu⟩ := hu
  rw [map_eq_bind, PMF.mem_support_bind_iff] at hu
  obtain ⟨y,hy,h⟩ := hu
  exact ⟨x,hx,y,hy,by simpa using h⟩

theorem oracle_local (A : Constraint Sym Q) (M : HMM Sym h) (n l : ℕ)
    (q : Q) (par : Params ℝ) (s : Rep Q ℝ Sym h) (t : Rep Q ℝ Sym h × Bool)
    (bs : List (Option (Fin h))) (ht : t ∈ (oracleLabels A M n par l q bs s).support) :
    ∀ u, u ≠ .mid l q → ∀ b, s.node u b = t.1.node u b := by
  induction bs generalizing s t with
  | nil =>
    simp [oracleLabels,pass] at ht
    subst t
    exact fun _ _ _ => rfl
  | cons b bs ih =>
    rw [oracleLabels] at ht
    obtain ⟨d,_,v,hv,rfl⟩ := chain_support ht
    intro u hu b'
    have he := ih _ v hv u hu b'
    simpa [writeRow, hu] using he

theorem oracle_peak_total (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (todo : List (ℕ × Q)) (s : Rep Q ℝ Sym h)
    (valid : ∀ x ∈ todo, x.1 < n ∧ x.2 ∈ layerStates A x.1)
    (fresh : ∀ x ∈ todo, rowCount par s x.1 (.mid x.1 x.2) = 0)
    (uniq : todo.Nodup) (u : (Rep Q ℝ Sym h × ℕ) × Bool)
    (hu : u ∈ (oracleRun A M n par todo s).support) :
    total A n par s ≤ total A n par u.1.1 ∧ u.1.2 ≤ total A n par u.1.1 := by
  induction todo generalizing s u with
  | nil =>
    simp [oracleRun, pass] at hu
    subst u
    simp
  | cons x xs ih =>
    obtain ⟨l,q⟩ := x
    rw [oracleRun] at hu
    obtain ⟨out,ht,w,hw,rfl⟩ := chain_support hu
    obtain ⟨v,hv,y,hy,rfl⟩ := chain_support hw
    simp [pass] at hy
    subst y
    let t := out.1
    have hs : ∀ u, u ≠ .mid l q → ∀ b, s.node u b = t.node u b :=
      oracle_local A M n l q par s out (labels h l) ht
    obtain ⟨hn,hnodup⟩ := List.nodup_cons.mp uniq
    have fresh' : ∀ x ∈ xs, rowCount par t x.1 (.mid x.1 x.2) = 0 := by
      rintro ⟨k,r⟩ hx
      have hne : UState.mid k r ≠ .mid l q := by
        intro he
        obtain ⟨rfl,rfl⟩ := UState.mid.inj he
        exact hn hx
      have hh := fresh (k,r) (List.mem_cons_of_mem _ hx)
      simp only [rowCount, hs _ hne] at hh ⊢
      exact hh
    obtain ⟨htv,hv'⟩ := ih t (fun x hx => valid x (List.mem_cons_of_mem _ hx)) fresh' hnodup v hv
    obtain ⟨hl,hq⟩ := valid (l,q) (by simp)
    have he := total_change A n l q par s t hl hq hs
    have hzero : rowCount par s l (.mid l q) = 0 := fresh (l,q) (by simp)
    exact ⟨le_trans (by omega) htv, max_le htv hv'⟩

theorem oracle_peak_schedule (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (par : Params ℝ) (u : (Rep Q ℝ Sym h × ℕ) × Bool)
    (hu : u ∈ (oracleRun A M n par (schedule A n) Rep.init).support) :
    u.1.2 ≤ total A n par u.1.1 := by
  refine (oracle_peak_total A M n par (schedule A n) Rep.init ?_ ?_ (schedule_unique A n) u hu).2
  · intro x hx
    obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact ⟨by simpa using hl, by simpa using hq⟩
  · intro x _
    simp [rowCount, Rep.init, Node.default]



open scoped ENNReal
theorem oracle_overflow_from_rows (A : Constraint Sym Q) (M : HMM Sym h)
    (n : ℕ) (par : Params ℝ) (hh : 0 < h) (hk : 0 < 1 + par.kappa)
    (hs : 0 < par.ns) (ht : 0 < par.nt)
    (hθ : 16 * (1+par.kappa) * par.ns * par.nt * h * cardQu A n ≤ (par.theta : ℝ))
    (hc : ∀ l ∈ Finset.range (n+1), ∀ u ∈ layer A n l, ∀ b ∈ labels h l,
      ∀ r ∈ Finset.range (par.ns * par.nt),
      ex (oracleRun A M n par (schedule A n) Rep.init)
        (fun v => (((v.1.1.node u b).S r).card : ENNReal)) ≤ ENNReal.ofReal (1 + par.kappa)) :
    (oracleRun A M n par (schedule A n) Rep.init).toOuterMeasure
      {v | par.theta ≤ v.1.2} ≤ ENNReal.ofReal (1/16) := by
  have hh' := overflow_from_peak A (oracleRun A M n par (schedule A n) Rep.init)
    (fun v => v.1.1) (fun v => v.1.2) n par hh hk hs ht hθ
    (oracle_peak_schedule A M n par) ∅
  simp only [goodCost, Set.notMem_empty, ite_false, not_false_eq_true, true_and] at hh'
  exact hh' hc

#print axioms oracle_overflow_from_rows
end NFALM.Analysis
