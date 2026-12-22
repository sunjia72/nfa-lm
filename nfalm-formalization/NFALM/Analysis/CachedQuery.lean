import NFALM.Analysis.ProductivityTable

/-! One-step updates of the forward vector and reached states. The cached
kernel uses membership columns for the canonical test. The equations here
are valid for every table, even outside the support of precomputation. -/
namespace NFALM.Analysis
open Program Interface
open scoped Classical
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

structure Frontier (Q : Type) (h : ℕ) where
  depth : ℕ
  reached : Finset Q
  masses : Option (Fin h) → ℝ

def frontier (A : Constraint Sym Q) (M : HMM Sym h) (x : List Sym) : Frontier Q h :=
  ⟨x.length,A.evalFrom {A.start} x,forward M.toHMMParams x⟩

def advance (A : Constraint Sym Q) (M : HMM Sym h) (u : Frontier Q h) (a : Sym) :
    Frontier Q h :=
  ⟨u.depth+1, u.reached.biUnion fun q => A.step q a,
    fun b' => match b' with
    | none => 0
    | some b' => ∑ b, u.masses b * M.psi a b b'⟩

omit [DecidableEq Sym] in
theorem advance_frontier (A : Constraint Sym Q) (M : HMM Sym h) (x : List Sym) (a : Sym) :
    advance A M (frontier A M x) a = frontier A M (x ++ [a]) := by
  simp [advance,frontier,Constraint.evalFrom,forward,List.foldl_append]
  funext b; cases b <;> rfl

def cacheChoice (A : Constraint Sym Q) (n l : ℕ) (R : Finset Q) (w : List Sym) :=
  if l < n ∧ l + w.length = n then cachedFirst R (cacheRow A w) else none

omit [Fintype Sym] [DecidableEq Sym] in
theorem cacheChoice_eq (A : Constraint Sym Q) (n l : ℕ) (R : Finset Q) (w : List Sym) :
    cacheChoice A n l R w = firstIn A n l R w := by
  rw [cacheChoice]
  split
  · rename_i h
    exact (cached_firstIn A n l R w h.1 h.2).symm
  · rename_i h
    have ht : ∀ q, accepts A n (.mid l q) w = false := by
      intro q
      simp [accepts]
      tauto
    simp [firstIn,ht]

variable [Fintype Q]

def cachedCell (A : Constraint Sym Q) (T : ProductivityTable Q h) (n : ℕ) (p : Params ℝ)
    (l : ℕ) (R : Finset Q) (s : Rep Q ℝ Sym h) (b : Fin h) : PMF ℝ :=
  if s.fail then PMF.pure 0 else
  let B := tableProductiveSet T n l R b
  if hb : B.Nonempty then
    let f := fun q => (s.node (.mid l q) (some b)).p
    let ρ := B.inf' hb f
    do
      let T ← (List.range (p.ns*p.nt)).mapM fun r => do
        let kept ← pmfRandom.reduce (queryCandidates s l b B r) fun z => ρ / f z.1
        pure ((kept.filter fun z => cacheChoice A n l R z.2.1 = some z.1).image Prod.snd)
      pure (batchMedian p ρ T)
  else PMF.pure 0

theorem cachedCell_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (x : List Sym) (s : Rep Q ℝ Sym h) (b : Fin h) :
    cachedCell A (productivityTable A M.toHMMParams n) n p x.length (A.evalFrom {A.start} x) s b =
    cellLaw A M.toHMMParams n p x s b := by
  simp only [cachedCell,tableProductiveSet_eq,cacheChoice_eq]
  rfl

def cachedEstimate (A : Constraint Sym Q) (T : ProductivityTable Q h) (n : ℕ) (p : Params ℝ)
    (u : Frontier Q h) (s : Rep Q ℝ Sym h) : PMF ℝ :=
  let z := ∑ c, u.masses c
  (ofFnM h (cachedCell A T n p u.depth u.reached s)).map fun v =>
    ∑ b : Fin h, u.masses (some b) / z * v b

theorem cachedEstimate_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) (p : Params ℝ)
    (x : List Sym) (s : Rep Q ℝ Sym h) :
    cachedEstimate A (productivityTable A M.toHMMParams n) n p (frontier A M x) s =
      estimateRep pmfRandom A M.toHMMParams n p x (A.evalFrom {A.start} x) s := by
  rw [estimate_factor,cachedEstimate]
  have he := funext (cachedCell_eq A M n p x s)
  simp only [frontier,he]
  rfl

def tableQuery (A : Constraint Sym Q) (T : ProductivityTable Q h) (n : ℕ)
    (st : PreState Q ℝ Sym h) (u : Frontier Q h) : PMF ℝ :=
  if u.depth = n then PMF.pure (if (u.reached ∩ A.accept).Nonempty then 1 else 0)
  else if (∑ b, u.masses b) = 0 then PMF.pure 0
  else (st.reps.mapM (cachedEstimate A T n st.par u)).map median

def cachedQuery (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ) :=
  tableQuery A (productivityTable A M.toHMMParams n) n

theorem cachedQuery_eq (A : Constraint Sym Q) (M : HMM Sym h) (n : ℕ)
    (st : PreState Q ℝ Sym h) (x : List Sym) :
    cachedQuery A M n st (frontier A M x) = compute pmfRandom A M.toHMMParams n st x := by
  rw [cachedQuery,tableQuery,funext (cachedEstimate_eq A M n st.par x)]
  rfl

#print axioms cachedQuery_eq
end
end NFALM.Analysis
