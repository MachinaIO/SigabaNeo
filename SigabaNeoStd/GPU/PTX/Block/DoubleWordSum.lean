import SigabaNeoStd.GPU.PTX.Block.DoubleWord

/-! # Addition of a pair of low and high words with carry -/

namespace PtxSym.Block.Scalar.DoubleWord
open Lachesis

def sum (x y : Pair) : Pair :=
  let lo := add (up x.1) (up y.1)
  let hi := add (up x.2) (add (up y.2) (carry lo base))
  (down lo,down hi)

theorem sum_eq {x y : ℕ} (hx : x < base*base) (hy : y < base*base) :
    sum (limbs x) (limbs y) = limbs ((x+y)%(base*base)) := by
  have a := lo_lt x
  have b := lo_lt y
  have c := hi_lt hx
  have d := hi_lt hy
  have e : (limbs x).1+(limbs y).1 < 2^128 := by unfold base at *; omega
  dsimp only [sum]
  rw [up_eq a,up_eq b,up_eq c,up_eq d,add_eq e,carry_eq e (by decide),
    down_eq,down_eq]
  split <;> rw [add_eq (x:=(limbs y).2) (by unfold base at *; omega),add_eq (by unfold base at *; omega)] <;>
    apply Prod.ext <;> simp only [limbs,base] at * <;> omega

theorem mac_eq {a b x : ℕ} (ha : a < base) (hb : b < base) (hx : x < base*base) :
    sum (mul b a) (limbs x) = limbs ((x+a*b)%(base*base)) := by
  rw [mul_eq hb ha,sum_eq (prod_lt hb ha) hx,Nat.mul_comm b a,Nat.add_comm]

end PtxSym.Block.Scalar.DoubleWord
