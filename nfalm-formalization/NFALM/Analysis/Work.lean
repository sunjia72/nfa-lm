import NFALM.Analysis.Scan
import NFALM.Analysis.RunningTime

/-! Worst-case work in the cached unit-cost model of the time appendix.
The count reserves slots for all edges and blocks, including empty ones.
A scan is one child atom visited for one parent NFA state. For each token
we charge m cache probes to form that parent's column and h expansions
with two reductions and at most m probes each. Online, each live row
is charged once per token across the entire decoder path. -/
namespace NFALM.Analysis
open Program
noncomputable section
variable {Sym Q : Type} [Fintype Sym] [DecidableEq Sym] [LinearOrder Q] {h : ℕ}

def slots (p : Params ℝ) : ℝ := (p.ns : ℝ)*p.nt+1

def repWork (a n m d : ℝ) (p : Params ℝ) (scan live : ℕ) : ℝ :=
  a*n*m^2*d^2*slots p + a*(m+d*(m+2))*scan +
  a*n*m*d*slots p + a*(m+1)*live

def baseWork (a n m d : ℝ) := a*n*m^2*d^2 + a*n*(m^2+d^2)

def work (A : Constraint Sym Q) [Fintype Q] (n : ℕ) (p : Params ℝ)
    (v : Fin p.nu → Rep Q ℝ Sym h × ℕ) : ℝ :=
  let a : ℝ := Fintype.card Sym
  let m : ℝ := Fintype.card Q
  baseWork a n m h + ∑ j, repWork a n m h p (v j).2
    (if (v j).1.fail then 0 else total A n p (v j).1)

theorem dim_mono {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) : x ≤ x*y := by
  simpa using mul_le_mul_of_nonneg_left hy hx

theorem repWork_bound (a n m d : ℝ) (p : Params ℝ) (s t : ℕ)
    (ha : 0 ≤ a) (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hs : (s:ℝ) ≤ m*(65*n*m*d*slots p)) (ht : (t:ℝ) ≤ 65*n*m*d*slots p) :
    repWork a n m d p s t ≤ 392*a*n*m^3*d^2*slots p := by
  have hp : 0 ≤ slots p := by unfold slots; positivity
  have hm' : 0 ≤ m := by linarith
  have hd' : 0 ≤ d := by linarith
  have hn' : 0 ≤ n := by linarith
  have h1 : m+d*(m+2) ≤ 4*m*d := by nlinarith [dim_mono hm' hd,dim_mono hd' hm]
  have h2 : m+1 ≤ 2*m^2*d := by
    nlinarith [dim_mono hm' hm,dim_mono (sq_nonneg m) hd]
  have h3 : m^2*d^2 ≤ m^3*d^2 := by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (show 2 ≤ 3 by decide)) (sq_nonneg d)
  have h4 : m*d ≤ m^3*d^2 := by
    refine le_trans ?_ h3
    gcongr <;> nlinarith
  unfold repWork
  rw [mul_assoc (a*n) (m^2),mul_assoc (a*n) m d]
  calc
    _ ≤ a*n*(m^3*d^2)*slots p + a*(4*m*d)*(m*(65*n*m*d*slots p)) +
        a*n*(m^3*d^2)*slots p + a*(2*m^2*d)*(65*n*m*d*slots p) := by gcongr
    _ = _ := by ring

theorem slots_pos (p : Params ℝ) : 1 ≤ slots p := by
  unfold slots
  exact le_add_of_nonneg_left (by positivity)

theorem storage_bound (n m d c : ℕ) (ε δ : ℝ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hc : c ≤ n*m+1) (he : 0 < ε) :
    let p := params Real.log ε δ n d c
    ((p.theta + d*(p.ns*p.nt) : ℕ):ℝ) ≤ 65*(n:ℝ)*m*d*slots p := by
  intro p
  have hk : ε/(6+ε) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc' : (c:ℝ) ≤ 2*(n:ℝ)*m := by
    have hnm : 1 ≤ n*m := Nat.mul_pos hn hm
    exact_mod_cast (show c ≤ 2*n*m by nlinarith)
  have ht : (p.theta:ℝ) ≤ 16*(1+ε/(6+ε))*(p.ns:ℝ)*p.nt*d*c+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (1:ℝ) ≤ (n:ℝ)*m := by exact_mod_cast (show 1 ≤ n*m from Nat.mul_pos hn hm)
  have h2 : (1:ℝ) ≤ (n:ℝ)*m*d := by exact_mod_cast (show 1 ≤ n*m*d from Nat.mul_pos (Nat.mul_pos hn hm) hd)
  have h3 := dim_mono (by positivity : 0 ≤ (d:ℝ)*(p.ns*p.nt:ℝ)) h1
  push_cast
  have ht' : (p.theta:ℝ) ≤ 16*(1+1)*(p.ns:ℝ)*p.nt*d*(2*n*m)+1 := by
    exact ht.trans (by gcongr)
  unfold slots
  linarith

theorem baseWork_bound (a n m d : ℝ) (p : Params ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    baseWork a n m d ≤ 3*a*n*m^3*d^2*slots p := by
  have hm2 : 1 ≤ m^2 := one_le_pow₀ hm
  have hd2 : 1 ≤ d^2 := one_le_pow₀ hd
  have hh : m^2*d^2 + (m^2+d^2) ≤ 3*m^2*d^2 := by
    nlinarith [dim_mono (sq_nonneg m) hd2,dim_mono (sq_nonneg d) hm2]
  calc
    _ = a*n*(m^2*d^2 + (m^2+d^2)) := by unfold baseWork; ring
    _ ≤ a*n*(3*m^2*d^2) := by gcongr
    _ = 3*a*n*m^2*d^2*1 := by ring
    _ ≤ _ := by
      have hm3 := pow_le_pow_right₀ hm (show 2 ≤ 3 by decide)
      have hp := slots_pos p
      gcongr

variable [Fintype Q]

theorem work_bound (A : Constraint Sym Q) (M : HMMParams ℝ Sym h) (n : ℕ)
    (hn : 0 < n) (hh : 0 < h) (hm : 0 < Fintype.card Q) (ε δ : ℝ) (he : 0 < ε)
    (p : Params ℝ) (hp : p = params Real.log ε δ n h (cardQu A n))
    (v : Fin p.nu → Rep Q ℝ Sym h × ℕ)
    (hv : ∀ j, v j ∈ (scanned A M n p (schedule A n) Rep.init).support) :
    work A n p v ≤ (3+392*(p.nu:ℝ))*Fintype.card Sym*n*(Fintype.card Q:ℝ)^3*h^2*slots p := by
  let B := p.theta + h*(p.ns*p.nt)
  have hb : (B:ℝ) ≤ 65*(n:ℝ)*Fintype.card Q*h*slots p := by
    unfold B
    rw [hp]
    exact storage_bound _ _ _ _ ε δ hn hm hh (cardQu_upper A n) he
  have hi : total A n p (Rep.init (h := h)) ≤ B := by
    rw [initial_rows A n h hn]
    exact Nat.le_add_left _ _
  have hm' : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast hm
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold work
  dsimp only
  refine le_trans (add_le_add (baseWork_bound _ _ _ _ p (by positivity) (by positivity) hm' hh')
    (Finset.sum_le_sum (g := fun _ => 392*(Fintype.card Sym:ℝ)*n*(Fintype.card Q:ℝ)^3*h^2*slots p) ?_)) ?_
  swap
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · intro j _
    obtain ⟨ht,r,hr,hs,_⟩ := snapshot A M n p _ _ B (Nat.le_add_right _ _) hi (schedule_desc A n) _ (hv j)
    apply repWork_bound _ _ _ _ _ _ _ (by positivity) hm' hh' hn'
    · have hc := hs.trans ((scanCharge_le A n p r).trans (Nat.mul_le_mul_left _ hr))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
      exact_mod_cast hc
    · refine le_trans ?_ hb
      split
      · simp
      · rename_i hx
        exact_mod_cast ht (by simpa using hx)

#print axioms work_bound
end
end NFALM.Analysis
