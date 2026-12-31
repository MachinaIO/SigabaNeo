import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillTerm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128

/-!
# Two's-complement magnitude and carry in the refinement loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

namespace Term

set_option exponentiation.threshold 400

variable {x s n i : ℕ} {y : ℤ}

theorem complement {a w : ℕ} (h : a < 2^w) : a ^^^ (2^w-1) = 2^w-1-a := by
  have e := BitVec.toNat_not (x := BitVec.ofNatLT a h)
  rw [← BitVec.xor_allOnes,BitVec.toNat_xor,BitVec.toNat_allOnes] at e
  exact e

theorem mask_eq (hy : |y| < 2^127) : mask y = if y < 0 then 2^64-1 else 0 := by
  change ofInt 64 (Lachesis.toInt 64 (hi y) / 2^63) = _
  rw [abs_lt] at hy
  unfold hi Lachesis.toInt ofInt
  split <;> split <;> omega

theorem sign_eq (hy : |y| < 2^127) : right (hi y) 63 = if y < 0 then 1 else 0 := by
  change (hi y % 2^64) >>> 63 = _
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (hi_lt _)]
  rw [abs_lt] at hy
  unfold hi
  split <;> omega

theorem bottom_eq (hy : |y| < 2^127) : bottom y = lo y + mask y := by
  change (lo y % 2^64 % 2^128 + mask y % 2^64 % 2^128) % 2^128 = _
  have h := lo_lt y
  rw [mask_eq hy]
  split <;> omega

theorem carryOut_eq (hy : |y| < 2^127) :
    carryOut y = if 2^64 ≤ lo y + mask y then 1 else 0 := by
  change (if Cmp.on .ge 128 false (bottom y) (2^64) then 1 else 0) = _
  rw [bottom_eq hy]
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  have h := lo_lt y
  rw [mask_eq hy]
  split_ifs <;> omega

theorem top_eq (hy : |y| < 2^127) : top y = hi y + (mask y + carryOut y) := by
  change (hi y % 2^64 % 2^128 +
    (mask y % 2^64 % 2^128 + carryOut y) % 2^128) % 2^128 = _
  have h := hi_lt y
  rw [carryOut_eq hy,mask_eq hy]
  split_ifs <;> omega

theorem magnitude_eq (hy : |y| < 2^127) (v : ℕ) :
    magnitude y v = if y < 0 then 2^64-1-v%2^64 else v%2^64 := by
  change (v % 2^128 % 2^64 ^^^ mask y) % 2^64 = _
  rw [mask_eq hy,Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^64 ∣ 2^128)]
  split
  · rw [complement (Nat.mod_lt _ (by decide))]
    omega
  · simp

theorem magnitude_lo (hy : |y| < 2^127) : magnitude y (bottom y) = lo |y| := by
  rw [magnitude_eq hy,bottom_eq hy,mask_eq hy]
  unfold lo
  split
  · rw [abs_of_neg (by assumption)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

theorem magnitude_hi (hy : |y| < 2^127) : magnitude y (top y) = hi |y| := by
  rw [magnitude_eq hy,top_eq hy,carryOut_eq hy,mask_eq hy]
  unfold hi lo
  split
  · rw [abs_of_neg (by assumption)]
    split <;> omega
  · rw [abs_of_nonneg (by omega)]
    split <;> omega

end Term


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
