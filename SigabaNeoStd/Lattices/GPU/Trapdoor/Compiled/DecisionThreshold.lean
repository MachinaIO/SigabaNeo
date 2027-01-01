import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillShift

/-!
# Reading the shifted words of the first interval
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option exponentiation.threshold 400

/-- The squared norm is divided by the square of the image scale. -/
def initialWord (base : ℕ) (v : ℤ) := v.toNat * 2^(144-2*Decision.shift base)

theorem scaled_eq (base : ℕ) (v : ℤ) :
    scaled base v = initialWord base v * 2^(64+Decision.shift base) := by
  have h := Decision.shift_le base
  rw [initialWord,scaled,mul_assoc,← pow_add,
    show 144-2*Decision.shift base+(64+Decision.shift base) = 208-Decision.shift base by omega]

theorem scaled_lt {base : ℕ} {v : ℤ} (h : initialWord base v < 2^256) :
    scaled base v < 2^352 := by
  have e := Decision.shift_le base
  rw [scaled_eq]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity))
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))

theorem aligned (base : ℕ) (v : ℤ) : initialWord base v % 2^64 = 0 := by
  have := Decision.shift_le base
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (pow_dvd_pow 2 (by omega)) _)

open Refill.Pair

/-- The low half of each shifted pair is exactly one word of the operand. -/
theorem pick (base : ℕ) (v : ℤ) (i : ℕ) :
    low32 (cut (Refill.Pair.pair (scaled base v) (i+2)) (Decision.shift base)) =
      u (Fixed.word (initialWord base v) i) := by
  rw [cut_low ((Decision.shift_le base).trans (by decide)),Fixed.word,Fixed.word,
    Nat.div_div_eq_div_mul,← pow_add,show Decision.shift base+32*(i+2) =
      64+Decision.shift base+32*i by ring,pow_add _ (64+Decision.shift base),
    ← Nat.div_div_eq_div_mul,scaled_eq,Nat.mul_div_cancel _ (by positivity)]

def tooLarge (x : ℕ) : UInt64 := if x < 2^230 then 0 else 1

theorem largeTest {x : ℕ} (hx : x < 2^256) :
    (if (UInt64.ofNat 63).toNat % 2^32 < (u (Fixed.word x 7)).toNat % 2^32
       then (1:UInt64) else 0) = tooLarge x := by
  rw [word_nat,Nat.mod_eq_of_lt (Fixed.word_lt _ _)]
  change (if 63 < x / 2^224 % 2^32 then (1:UInt64) else 0) = _
  unfold tooLarge
  split_ifs <;> first | rfl | omega

namespace Stack

def left := written [field 0,field 1,field 2,field 3,field 4,field 5,field 6,field 7]
def right := written [field 8,field 9,field 10,field 11,field 12,field 13,field 14,field 15]

theorem storeLeft (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (x : ℕ) (m : Mem)
    (i : ℕ) (hi : i < 8) :
    Store ((machine base w key draw work coins heap).env threadZero) (image x 256 m) (.sp .local)
      4 (1572864+4*i) (u (Fixed.word x i)).toNat (field i) := by
  apply store base w _ _ _ _ _ (by omega)
  rw [word_nat,Nat.mod_eq_of_lt (Fixed.word_lt _ _),words,ite_eq_left hi]

end Stack

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
