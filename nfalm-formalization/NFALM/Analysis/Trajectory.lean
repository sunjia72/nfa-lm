import NFALM.Analysis.Frozen
namespace NFALM.PaperAudit
open Analysis
open scoped Classical ENNReal
noncomputable section
variable {Sym : Type} [Fintype Sym]

def tokenLaw (p : Kernel Sym) (x : List Sym) : PMF Sym :=
  ⟨fun a => ENNReal.ofReal (p.prob x.length x.get a), by
    convert hasSum_fintype (fun a => ENNReal.ofReal (p.prob x.length x.get a)) using 1
    simp only [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg _ _ a),
      p.total,ENNReal.ofReal_one]⟩

theorem tokenLaw_apply (p : Kernel Sym) (x : List Sym) (a : Sym) :
    tokenLaw p x a = ENNReal.ofReal (p.prob x.length x.get a) := rfl

def trajectory (p : Kernel Sym) : ℕ → List Sym → PMF (List Sym)
  | 0, x => PMF.pure x
  | k+1, x => (tokenLaw p x).bind fun a => trajectory p k (x ++ [a])

/-- Split at the last token rather than the first. -/
theorem trajectory_last (p : Kernel Sym) (n : ℕ) (x : List Sym) :
    trajectory p (n+1) x = (trajectory p n x).bind fun y =>
      (tokenLaw p y).map fun a => y ++ [a] := by
  induction n generalizing x with
  | zero =>
    rw [trajectory,trajectory,PMF.pure_bind,Analysis.map_eq_bind]
    simp only [trajectory]
  | succ n ih =>
    conv_rhs => rw [trajectory,PMF.bind_bind]
    rw [trajectory]
    exact congrArg (PMF.bind _) (funext fun a => ih (x ++ [a]))

theorem append_mass (p : Kernel Sym) (q : PMF (List Sym)) (x : List Sym) (a : Sym) :
    (q.bind fun y => (tokenLaw p y).map fun b => y ++ [b]) (x ++ [a]) =
      q x * tokenLaw p x a := by
  rw [PMF.bind_apply,tsum_eq_single x]
  · rw [Analysis.map_eq_bind,PMF.bind_apply,tsum_eq_single a]
    · simp [PMF.pure_apply]
    · intro b hb
      simp [PMF.pure_apply, Ne.symm hb]
  · intro y hy
    rw [Analysis.map_eq_bind,PMF.bind_apply]
    suffices (∑' b, tokenLaw p y b * PMF.pure (y ++ [b]) (x ++ [a])) = 0 by rw [this,mul_zero]
    refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) ?_).trans tsum_zero
    intro b
    have hn : x ++ [a] ≠ y ++ [b] := by
      intro he
      have hl : x.length = y.length := by simpa using congrArg List.length he
      exact hy (List.append_inj he hl).1.symm
    simp [PMF.pure_apply,hn]

theorem tokenLaw_ofFn (p : Kernel Sym) (n : ℕ) (x : Fin n → Sym) (a : Sym) :
    tokenLaw p (List.ofFn x) a = ENNReal.ofReal (p.prob n x a) := by
  rw [tokenLaw_apply]
  generalize hy : List.ofFn x = y
  have hl : y.length = n := by simp [← hy]
  subst n
  have hx : x = y.get := List.ofFn_injective (hy.trans (List.ofFn_get y).symm)
  rw [hx]

theorem trajectory_apply (p : Kernel Sym) (n : ℕ) (x : Fin n → Sym) :
    trajectory p n [] (List.ofFn x) = ENNReal.ofReal (p.law n x) := by
  induction n with
  | zero => simp [trajectory,Kernel.law,PMF.pure_apply]
  | succ n ih =>
    rw [trajectory_last,List.ofFn_succ',List.concat_eq_append,append_mass,ih,tokenLaw_ofFn,
      Kernel.law,ENNReal.ofReal_mul (p.law_nonneg _ _)]
    rfl

#print axioms trajectory_apply
end
end NFALM.PaperAudit
