import NFALM.Analysis.FallbackCost
import NFALM.Analysis.DecoderCost
import NFALM.Analysis.Fused

/-! A costed decoder. The state passed to each recursive call contains
the current forward vector and NFA frontier. The fallback branch charges
all remaining positions, including the one where normalization failed. -/
namespace NFALM.Analysis
open Program
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [LinearOrder Sym] [Fintype Q] [LinearOrder Q] {h : ℕ}

def decodeStep (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (st : PreState Q ℝ Sym h) (u : Frontier Q h) : PMF (List (Sym × ℝ)) :=
  (Finset.univ.sort (· ≤ ·)).mapM fun a => do
    let z ← cachedQuery A M n st (advance A M u a)
    pure (a,z)

def fallbackOps (a m h : ℕ) (k : ℕ) : ℝ := (a:ℝ)*k*tokenOps m h

def timedLoop (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p : Params ℝ) (reps : Runs Q Sym h p)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) :
    ℕ → List Sym → Frontier Q h → PMF (List Sym × ℝ)
  | 0, x, _ => PMF.pure (x,0)
  | k+1, x, u =>
    (decodeStep A M n ⟨p,List.ofFn reps⟩ u).bind fun es =>
      let z := fusedScores (lm x) es
      let c := stepOps A M n p reps u
      if z.2 = 0 then
        PMF.pure (x ++ cachedCompletion A (k+1) u.reached,
          c + fallbackOps (Fintype.card Sym) (Fintype.card Q) h (k+1))
      else (draw (weightAt z.1)).bind fun a =>
        (timedLoop A M n p reps draw lm k (x ++ [a]) (advance A M u a)).map
          fun out => (out.1,c+out.2)

theorem timedLoop_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p : Params ℝ) (reps : Runs Q Sym h p)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ)
    (k : ℕ) (x : List Sym) (hx : x.length + k = n) :
    (timedLoop A M n p reps draw lm k x (frontier A M x)).map Prod.fst =
      fusedLoop A M n ⟨p,List.ofFn reps⟩ draw lm k x := by
  induction k generalizing x with
  | zero => rw [timedLoop,fusedLoop,PMF.pure_map]; rfl
  | succ k ih =>
    rw [timedLoop,fusedLoop,PMF.map_bind,decodeStep]
    simp only [advance_frontier,cachedQuery_eq,pmf_bind_eq,pmf_pure_eq]
    congr 1
    funext es
    split
    · rw [PMF.pure_map,cachedCompletion_eq,show n-x.length = k+1 by omega]
      rfl
    · rw [PMF.map_bind]
      congr 1
      funext a
      rw [PMF.map_comp]
      exact ih _ (by simp; omega)

theorem timedLoop_bound (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (p : Params ℝ) (reps : Runs Q Sym h p)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ)
    (k : ℕ) (x : List Sym) (hx : x.length + k = n)
    (out : List Sym × ℝ) (ho : out ∈ (timedLoop A M n p reps draw lm k x (frontier A M x)).support) :
    out.2 + spent A n p reps x.length ≤ spent A n p reps n +
      fallbackOps (Fintype.card Sym) (Fintype.card Q) h k := by
  induction k generalizing x out with
  | zero =>
    simp [timedLoop] at ho
    subst out
    simp [fallbackOps,show x.length = n by omega]
  | succ k ih =>
    have hs := stepOps_le A M n p reps x (by omega)
    rw [timedLoop,PMF.mem_support_bind_iff] at ho
    obtain ⟨es,_,ho⟩ := ho
    dsimp only at ho
    split at ho
    · simp at ho
      subst out
      have hb := hs.trans (spent_mono A n p reps (by omega : x.length+1 ≤ n))
      dsimp only
      linarith
    · rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨a,_,ho⟩ := ho
      rw [PMF.mem_support_map_iff,advance_frontier] at ho
      obtain ⟨v,hv,rfl⟩ := ho
      have hi := ih (x ++ [a]) (by simp; omega) v hv
      rw [List.length_append,List.length_singleton] at hi
      have hm : fallbackOps (Fintype.card Sym) (Fintype.card Q) h k ≤
          fallbackOps (Fintype.card Sym) (Fintype.card Q) h (k+1) := by
        unfold fallbackOps tokenOps
        gcongr
        omega
      dsimp only
      linarith

#print axioms timedLoop_eq
#print axioms timedLoop_bound
end
end NFALM.Analysis
