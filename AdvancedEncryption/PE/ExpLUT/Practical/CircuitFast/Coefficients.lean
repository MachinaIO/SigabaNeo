import PE.ExpLUT.Practical.CircuitFast.Factor

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open FastTransform
variable (σ : BVExpr.Assignment)
open PreimageSampling SpectralSampler
variable {p : Params} {P : Profile p} {I : Input p} {x : Seeds P}

def total : {n : ℕ} → (Fin n → Pair) → Pair
  | 0,_ => Pair.constant ⟨0,0⟩
  | _+1,f => (f 0).plus (total fun i => f i.succ)

theorem total_ok (f : Fin n → Pair) :
    Pair.read σ (total f) = FastTransform.sumC Finset.univ (fun i => Pair.read σ (f i)) := by
  induction n with
  | zero => simp [total,Pair.constant_ok,FastTransform.sumC]
  | succ n ih =>
    rw [total,Pair.plus_ok,ih]
    simp only [FastTransform.sumC,plusC,Fin.sum_univ_succ]

theorem fwd_at (d : ℕ) (v : Fin n → Pair) (i : Fin n) :
    Pair.read σ (fwd d v i) = rawForward d (fun j => Pair.read σ (v j)) i :=
  congrFun (fwd_ok σ d v) i

abbrev TrapInput (p : Params) := Fin p.mBar → Fin p.tau → Fin p.n → ZExpr
abbrev SeedInput (p : Params) := Fin (p.mB*p.n) → ZExpr
def trap (d : ℕ) (t : TrapInput p) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :=
  fwd d (fun i => Pair.real ((t a k i).prod (.lit rawOne))) j

def seed (d : ℕ) (v : SeedInput p) (a : SpectralSampler.Row p) (j : Fin p.n) :=
  fwd d (fun i => Pair.real (((v (index a i)).prod (.lit rawOne)).mul64 (.lit (2^16)))) j

def entry (d : ℕ) (t : TrapInput p) (P : Profile p) (j : Fin p.n) (a b : Fin p.mBar) :=
  let z := trap d t j
  let g := total (fun k => (z k a).times (z k b).adj)
  (Pair.constant ⟨if a = b then rawBase P else 0,0⟩).minus (g.scale (.lit (rawAlpha P)))

def lower (d : ℕ) (t : TrapInput p) (P : Profile p) (j : Fin p.n) (i k : Fin p.mBar) :=
  scaled (factor (herm (entry d t P j))) k i

variable {t : TrapInput p} {v : SeedInput p}
  (ht : ∀ a k i, (t a k i).value σ = (I.T a k i).valMinAbs)
  (hv : ∀ i, (v i).value σ = (x i).valMinAbs)

include hv in
theorem seed_ok (d : ℕ) (a : SpectralSampler.Row p) (j : Fin p.n) :
    Pair.read σ (seed d v a j) = rawWhite d P x a j := by
  simp only [seed,fwd_at,Pair.real_ok,ZExpr.mul64,ZExpr.quot_ok,ZExpr.prod_ok,ZExpr.lit_ok,hv]
  rfl

include ht
theorem trap_ok (d : ℕ) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :
    Pair.read σ (trap d t j k a) = rawTrap d I.T j k a := by
  simp only [trap,fwd_at,Pair.real_ok,ZExpr.prod_ok,ZExpr.lit_ok,ht]
  rfl

theorem entry_ok (d : ℕ) (P : Profile p) (j : Fin p.n) (a b : Fin p.mBar) :
    Pair.read σ (entry d t P j a b) = rawEntry d I P j a b := by
  simp only [entry,Pair.minus_ok,Pair.constant_ok,Pair.scale_ok,ZExpr.lit_ok,total_ok,Pair.times_ok,
    Pair.adj_ok,trap_ok σ ht]
  rfl

theorem lower_ok (d : ℕ) (P : Profile p) (j : Fin p.n) (a b : Fin p.mBar) :
    Pair.read σ (lower d t P j a b) = rawLower d I P j a b := by
  have ha : matrix σ (herm (entry d t P j)) = rawAssembly d I P j := by
    funext i l
    rw [herm_ok]
    simp only [matrix,entry_ok σ ht]
    rfl
  rw [lower,scaled_ok,factor_ok,ha]
  rfl

end
end ExpLUTSaved.KeyNet.Fast.Emit
