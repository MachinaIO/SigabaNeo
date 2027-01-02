import SigabaNeoStd.Lattices.GPU.Runtime.Wide
import SigabaNeoStd.Lattices.GPU.Runtime.WideCompare
import SigabaNeoStd.Lattices.GPU.Runtime.WordOps

namespace SigabaNeo.Lattices.GPU.Runtime.Wide
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

/-! The same correction is used after estimating either a one-word or a
two-word quotient. The uncorrected remainder may span two words. -/
open Regs DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)
variable {x y p : ℕ}

theorem estimated (l : x < D) (p : ℕ) :
    Wide.estimate (limbs x) (Wide.mu p) = limbs (Barrett.quotient x p) := by
  rw [Wide.estimate_eq,Wide.mu,Reciprocal.estimate_eq l (Reciprocal.reciprocal_lt p),
    Barrett.estimate_quotient]

theorem correctionStep (l : x < D) (b : 0 < y) :
    let q := Barrett.quotient x y
    let r := x-q*y
    q+(decide (y ≤ r)).toNat = x/y ∧ (if decide (y ≤ r) then r-y else r) = x%y := by
  intro q r
  obtain ⟨low,high⟩ := Barrett.bounds l b
  have qr : q*y ≤ x := low
  have rr : r < 2*y := by unfold r q;omega
  have a : r%y = x%y := by
    calc
      _ = (r+q*y)%y := by simp
      _ = _ := by rw [Nat.sub_add_cancel qr]
  by_cases e : y ≤ r
  · rw [decide_eq_true e,ite_eq_left rfl,show true.toNat = 1 from rfl,← a,
      Nat.mod_eq_sub_mod e,Nat.mod_eq_of_lt (by omega : r-y < y)]
    exact ⟨(Nat.div_eq_of_lt_le (by rw [Nat.add_mul,one_mul];unfold r at *;omega)
      (by rw [Nat.add_mul,Nat.add_mul,one_mul];unfold r at *;omega)).symm,rfl⟩
  · simp only [decide_eq_false e,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero]
    exact ⟨(Nat.div_eq_of_lt_le qr (by rw [Nat.add_mul,one_mul];unfold r at *;omega)).symm,
      (Nat.mod_eq_of_lt (Nat.lt_of_not_ge e)).symm.trans a⟩

end SigabaNeo.Lattices.GPU.Runtime.Wide
