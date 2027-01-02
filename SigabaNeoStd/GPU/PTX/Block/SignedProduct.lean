import SigabaNeoStd.GPU.PTX.Block.DoubleWordSum
import SigabaNeoStd.GPU.PTX.Block.Quotient

/-! # Low 128 bits of a sign-extended word times an unsigned word -/

namespace PtxSym.Block.Scalar.DoubleWord

open Lachesis

variable {x y : ℕ}

theorem timesWord_wrap (x : ℕ) (hy : y < base) :
    timesWord (limbs x) y = limbs ((x*y)%(base*base)) := by
  have pair := high_eq (show x%base < base from lo_lt x) hy
  have eq : x*y = x%base*y + base*(x/base*y) := by
    rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
  have quo : x*y/base = x%base*y/base+x/base*y := by
    conv => lhs; rw [eq,Nat.add_mul_div_left _ _ (by decide)]
  refine Prod.ext ?_ ?_
  · change (x%base*y)%base = (x*y)%(base*base)%base
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_mod]
  · simp only [timesWord,plus_eq,pair,low_eq,limbs]
    rw [Nat.add_mod_mod,← quo,Nat.mod_mul_right_div_self]

theorem signed_limbs (hx : x < base) :
    (x,IntOp.signedRight x 63) = limbs (ofInt 128 (Lachesis.toInt 64 x)) := by
  rw [IntOp.signedRight_eq _ (by decide)]
  apply Prod.ext <;> simp only [limbs,base,ofInt,Lachesis.toInt] at * <;>
    split_ifs <;> omega

theorem signed_times (hx : x < base) (hy : y < base) :
    timesWord (x,IntOp.signedRight x 63) y =
      limbs ((ofInt 128 (Lachesis.toInt 64 x)*y)%2^128) := by
  rw [signed_limbs hx,timesWord_wrap _ hy];rfl

theorem scalar_pair (hx : x < base) : (x,0) = limbs x :=
  Prod.ext (Nat.mod_eq_of_lt hx).symm (Nat.div_eq_of_lt hx).symm

end PtxSym.Block.Scalar.DoubleWord
