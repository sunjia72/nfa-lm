import NFALM.Analysis.Categorical
import NFALM.Analysis.TimedLoop
import NFALM.Analysis.Proportional

/-! Execute token sampling by a finite scan and retain the number of
Bernoulli trials. The other online charges remain those of timedLoop. -/
namespace NFALM.Analysis
open Program PaperAudit
open scoped Classical
noncomputable section
variable {Sym : Type} [Fintype Sym]

theorem linearDraw_eq (p : Kernel Sym) : linearDraw p = proportional p := by
  funext w
  apply PMF.ext
  intro a
  by_cases ht : (∀ a, 0 ≤ w a) ∧ 0 < ∑ a, w a
  · rw [linearDraw_apply p w ht.1 ht.2,proportional_apply p w ht.1 ht.2]
  · rw [linearDraw_default p w ht,proportional,dite_eq_right ht,tokenLaw_apply]
    have he : (Fin.elim0 : Fin 0 → Sym) = ([] : List Sym).get := by
      funext i
      exact Fin.elim0 i
    rw [he]; rfl

variable {Q : Type} [LinearOrder Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

def sampledLoopWith (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p : Params ℝ) (reps : Runs Q Sym h p) (lm : Kernel Sym) :
    (Frontier Q h → PMF (List (Sym × ℝ))) →
    ℕ → List Sym → Frontier Q h → PMF ((List Sym × ℝ) × ℕ)
  | _, 0, x, _ => PMF.pure ((x,0),0)
  | scores, k+1, x, u =>
    (scores u).bind fun es =>
      let z := fusedScores (lmOf lm x) es
      let c := stepOps A M n p reps u
      if z.2 = 0 then
        PMF.pure ((x ++ cachedCompletion A (k+1) u.reached,
          c + fallbackOps (Fintype.card Sym) (Fintype.card Q) h (k+1)),0)
      else (countedDraw lm (weightAt z.1)).bind fun a =>
        (sampledLoopWith A M n p reps lm scores k (x ++ [a.1]) (advance A M u a.1)).map
          fun out => ((out.1.1,c+out.1.2),a.2+out.2)

/- The shared table, alphabet order and list of repetitions are fixed
   before the first query. The full random score table is never built. -/
def preparedScores (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (st : PreState Q ℝ Sym h) : Frontier Q h → PMF (List (Sym × ℝ)) :=
  let T := productivityTable A M.toHMMParams n
  let alphabet := (Finset.univ : Finset Sym).sort (· ≤ ·)
  fun u => alphabet.mapM fun a => do
    let z ← tableQuery A T n st (advance A M u a)
    pure (a,z)

theorem preparedScores_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (st : PreState Q ℝ Sym h) : preparedScores A M n st = decodeStep A M n st := rfl

def sampledLoop (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p : Params ℝ) (reps : Runs Q Sym h p) (lm : Kernel Sym) :=
  sampledLoopWith A M n p reps lm (preparedScores A M n ⟨p,List.ofFn reps⟩)

theorem sampledLoop_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p : Params ℝ) (reps : Runs Q Sym h p) (lm : Kernel Sym)
    (k : ℕ) (x : List Sym) (u : Frontier Q h) :
    (sampledLoop A M n p reps lm k x u).map Prod.fst =
      timedLoop A M n p reps (proportional lm) (lmOf lm) k x u := by
  rw [sampledLoop,preparedScores_eq]
  induction k generalizing x u with
  | zero => rw [sampledLoopWith,timedLoop,PMF.pure_map]
  | succ k ih =>
    rw [sampledLoopWith,timedLoop,PMF.map_bind]
    congr 1
    funext es
    dsimp only
    split
    · rw [PMF.pure_map]
    · rw [PMF.map_bind,← linearDraw_eq lm,linearDraw,PMF.bind_map]
      congr 1
      funext a
      simp only [Function.comp_apply,linearDraw_eq]
      rw [← ih,PMF.map_comp,PMF.map_comp]
      rfl

theorem sampledLoop_trials (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p : Params ℝ) (reps : Runs Q Sym h p) (lm : Kernel Sym)
    (k : ℕ) (x : List Sym) (u : Frontier Q h) (t : (List Sym × ℝ) × ℕ)
    (ht : t ∈ (sampledLoop A M n p reps lm k x u).support) :
    t.2 ≤ Fintype.card Sym * k := by
  unfold sampledLoop at ht
  induction k generalizing x u t with
  | zero =>
    simp [sampledLoopWith] at ht
    simp [ht]
  | succ k ih =>
    rw [sampledLoopWith,PMF.mem_support_bind_iff] at ht
    obtain ⟨es,_,ht⟩ := ht
    dsimp only at ht
    split at ht
    · simp at ht
      simp [ht]
    · rw [PMF.mem_support_bind_iff] at ht
      obtain ⟨a,ha,ht⟩ := ht
      rw [PMF.mem_support_map_iff] at ht
      obtain ⟨v,hv,rfl⟩ := ht
      rw [Nat.mul_succ,Nat.add_comm (Fintype.card Sym * k)]
      exact Nat.add_le_add (countedDraw_bound _ _ _ ha) (ih _ _ _ hv)

#print axioms linearDraw_eq
#print axioms sampledLoop_eq
#print axioms sampledLoop_trials
end
end NFALM.Analysis
