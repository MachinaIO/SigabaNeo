import SigabaNeoStd.GPU.PTX.Block.Width

/-! # Branches and conditional corrections on unsigned words -/

namespace PtxSym.Block.Scalar.IntOp
open Lachesis

def ltU (w x y : ℕ) := AluOp.apply (.setp .lt w false) [x,y]
def geU (w x y : ℕ) := AluOp.apply (.setp .ge w false) [x,y]
def both (x y : ℕ) := AluOp.apply (.and 1) [x,y]
def either (x y : ℕ) := AluOp.apply (.or 1) [x,y]
def choose (x y z : ℕ) := AluOp.apply .selp [x,y,z]

variable {x y w : ℕ}

theorem ltU_eq (hx : x < 2^w) (hy : y < 2^w) : ltU w x y = bit (decide (x < y)) := by
  simp only [ltU,bit,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_lt]

theorem geU_eq (hx : x < 2^w) (hy : y < 2^w) : geU w x y = bit (decide (y ≤ x)) := by
  simp only [geU,bit,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_le]

theorem lt_branch (hx : x < 2^w) (hy : y < 2^w) : taken (ltU w x y) = decide (x < y) := by
  rw [ltU_eq hx hy,taken_bit]

theorem both_eq (a b : Bool) : both (bit a) (bit b) = bit (a && b) := by
  cases a <;> cases b <;> rfl

theorem either_eq (a b : Bool) : either (bit a) (bit b) = bit (a || b) := by
  cases a <;> cases b <;> rfl

theorem choose_eq (x y : ℕ) (a : Bool) : choose x y (bit a) = if a then x else y := by
  cases a <;> rfl

theorem wrap_sub (x y : ℕ) (h : y ≤ x+2^w) :
    AluOp.apply (.sub w) [x,y] = (x+2^w-y)%2^w := by
  rw [← asNat,Int.natCast_sub h,Int.natCast_add,add_sub_right_comm]
  change ofInt w ((x:ℤ)-y) = ofInt w (((x:ℤ)-y)+↑(2^w:ℕ))
  rw [ofInt,ofInt,Int.natCast_pow,Int.cast_ofNat_Int,Int.add_emod_right]

theorem mulHi_eq (hx : x < 2^w) (hy : y < 2^w) :
    AluOp.apply (.mulHi w false) [x,y] = x*y/2^w := by
  have l : x*y/2^w < 2^w := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (Nat.mul_lt_mul_of_lt_of_lt hx hy)
  simp only [AluOp.apply,product,Bool.false_eq_true,ite_false,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  change ofInt w (↑(x*y:ℕ) / (2:ℤ)^w) = _
  rw [show (2:ℤ)^w = ↑(2^w:ℕ) by simp,← Int.natCast_ediv,asNat,Nat.mod_eq_of_lt l]

end PtxSym.Block.Scalar.IntOp
