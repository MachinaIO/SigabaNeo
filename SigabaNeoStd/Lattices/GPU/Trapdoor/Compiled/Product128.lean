import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Scratch
import SigabaNeoStd.GPU.PTX.Block.DoubleWord

/-! # The two low limbs of signed 128-bit products -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

open PtxSym PtxSym.Block PtxSym.Block.Scalar Lachesis

set_option maxHeartbeats 1800000

theorem lo_lt (a : ℤ) : lo a < 2^64 := by unfold lo;omega
theorem hi_lt (a : ℤ) : hi a < 2^64 := lo_lt _

theorem word_lo (a : ℤ) : (u (lo a)).toNat = lo a := toNat_ofNat_lt (lo_lt a)
theorem word_hi (a : ℤ) : (u (hi a)).toNat = hi a := toNat_ofNat_lt (hi_lt a)
theorem signed_lo {a : ℤ} (ha : |a| < 2^63) : Lachesis.toInt 64 (lo a) = a := by
  rw [abs_lt] at ha
  unfold Lachesis.toInt lo
  split <;> omega

theorem product_lo (a b : ℤ) : u (lo a) * u (lo b) = u (lo (a*b)) := by
  rw [← UInt64.ofNat_mul]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat',word_lo]
  unfold lo
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_mul,Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),Int.mul_emod a b]
  rfl

private theorem quotient (a b : ℤ) :
    a*b/2^64 = a%2^64 * (b%2^64)/2^64 +
      (a%2^64 * (b/2^64) + a/2^64 * (b%2^64)) + 2^64*(a/2^64*(b/2^64)) := by
  have eq : a*b = a%2^64 * (b%2^64) +
      2^64 * (a%2^64 * (b/2^64) + a/2^64 * (b%2^64) + 2^64*(a/2^64*(b/2^64))) := by
    calc
      _ = (a%2^64+2^64*(a/2^64))*(b%2^64+2^64*(b/2^64)) := by
        rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
      _ = _ := by ring
  rw [eq,Int.add_mul_ediv_left _ _ (by decide),← add_assoc]

theorem product_hi (a b : ℤ) :
    hi64 (u (lo a)) (u (lo b)) + u (lo a) * u (hi b) + u (hi a) * u (lo b) = u (hi (a*b)) := by
  have h : hi64 (u (lo a)) (u (lo b)) = u (lo (a%2^64 * (b%2^64) / 2^64)) := by
    rw [hi64,word_lo,word_lo]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat',word_lo]
    unfold lo
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_ediv,Int.natCast_mul,Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    rfl
  rw [h,show hi b = lo (b/2^64) from rfl,show hi a = lo (a/2^64) from rfl,
    product_lo,product_lo]
  have add (x y : ℤ) : u (lo x) + u (lo y) = u (lo (x+y)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,word_lo,word_lo,word_lo]
    unfold lo
    omega
  rw [add,add]
  unfold hi lo
  rw [quotient a b,Int.add_mul_emod_self_left,add_assoc]
  have cross (x y z : ℤ) :
      (x * y + z * b) % 2^64 = (x%2^64 * y + z * (b%2^64)) % 2^64 := by
    rw [Int.add_emod,Int.add_emod (x%2^64 * y),Int.mul_emod x y,
      Int.mul_emod (x%2^64) y,Int.mul_emod z b,Int.mul_emod z (b%2^64)]
    simp only [Int.emod_emod]
  rw [Int.add_emod, cross a (b/2^64) (a/2^64), ← Int.add_emod]

open DoubleWord

theorem mul_lo (a b : ℤ) : low (lo a) (lo b) = lo (a*b) := by
  have h := congrArg UInt64.toNat (product_lo a b)
  rw [low_eq]
  simpa only [UInt64.toNat_mul,word_lo] using h

theorem mul_hi (a b : ℤ) :
    DoubleWord.plus (DoubleWord.plus (high (lo a) (lo b)) (low (lo a) (hi b))) (low (hi a) (lo b)) =
      hi (a*b) := by
  have h := congrArg UInt64.toNat (product_hi a b)
  have ht : lo a*lo b/2^64 < 2^64 := DoubleWord.hi_lt (prod_lt (lo_lt a) (lo_lt b))
  simp only [hi64,UInt64.toNat_add,UInt64.toNat_mul,word_lo,word_hi] at h
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt ht] at h
  rw [high_eq (lo_lt _) (lo_lt _),plus_eq,plus_eq,low_eq,low_eq]
  exact h

theorem sign_limb {a : ℤ} (ha : |a| < 2^63) :
    AluOp.apply (.shr 64 true) [lo a,63] = hi a := by
  change ofInt 64 (Lachesis.toInt 64 (lo a) / 2^63) = _
  rw [signed_lo ha]
  rw [abs_lt] at ha
  unfold ofInt hi
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
