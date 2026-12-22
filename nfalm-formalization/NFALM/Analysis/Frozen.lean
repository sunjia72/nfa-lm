import NFALM.Analysis.ProgramScores

/-! The paper's generation loop after fixing the query coins.
Token draws remain random. -/
namespace NFALM.PaperAudit
open Analysis Program
noncomputable section
variable {Sym Q : Type} [LinearOrder Sym] [LinearOrder Q] [Fintype Sym] [Fintype Q]

def frozenLoop (A : Constraint Sym Q) (n : ℕ) (t : Table Sym n)
    (draw : (Sym → ℝ) → PMF Sym) (lm : List Sym → Sym → ℝ) :
    ℕ → List Sym → PMF (List Sym)
  | 0, x => PMF.pure x
  | k+1, x =>
    let w := fun a => lm x a * lookupScores t x.length x.get a
    if (∑ a, w a) = 0 then PMF.pure (x ++ completion A (n - x.length) (A.evalFrom {A.start} x))
    else (draw w).bind fun a => frozenLoop A n t draw lm k (x ++ [a])

end
end NFALM.PaperAudit
