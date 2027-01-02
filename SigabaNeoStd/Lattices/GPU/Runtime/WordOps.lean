import SigabaNeoStd.Lattices.GPU.Runtime.BitOps

namespace SigabaNeo.Lattices.GPU.Runtime.BitOps
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

open Regs DoubleWord
local notation "B" => (2^64 : ℕ)
variable {x y n : ℕ}

def join (x y : ℕ) := AluOp.apply (.or 64) [x,y]
def min64 (x y : ℕ) := AluOp.apply (.min 64 false) [x,y]

theorem min64_eq (a : x < B) (b : y < B) : min64 x y = min x y := by
  simp only [min64,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt b,Int.ofNat_lt,decide_eq_true_eq]
  split <;> omega

theorem join_eq (x : ℕ) (hy : y < 2^n) (b : n ≤ 64) :
    join (scaled x n) y = (2^n*x+y)%B := by
  rw [join,scaled_eq b,Nat.mul_comm x]
  change (_ ||| y)%B = _
  rw [Nat.or_mod_two_pow,Nat.mod_mod,← Nat.or_mod_two_pow,← Nat.two_pow_add_eq_or_of_lt hy]

end SigabaNeo.Lattices.GPU.Runtime.BitOps
