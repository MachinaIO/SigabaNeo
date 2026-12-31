import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord

/-!
# Word arithmetic of the 36-bit right shift in decision_first_kernel

Instructions 391 to 419 drop word zero of a nine-word product and shift the
remaining eight words right by four bits. For a product divisible by `2^144`
the discarded bits vanish, so the rounded-up shift equals the plain quotient.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

/-- Bits 4 to 31 of `y` below the low four bits of `x`. -/
def join (x y : UInt64) : UInt64 := low32 (shl32 x 28 ||| shrw 32 y 4)

/-- The top output word, which also reads four bits of the 64-bit carry `c`. -/
def crown (c x : UInt64) : UInt64 :=
  low32 (low32 (low32 (shrw 64 c 4) &&& 4026531840) ||| shrw 32 x 4)

/-- The test of the discarded bits made by instructions 417 to 419. -/
def exact (x y : UInt64) : UInt64 :=
  if (low32 (low32 (y &&& 15) ||| x)).toNat % 2^32 = (u 0).toNat % 2^32 then 1 else 0

theorem shl28 (x : UInt64) : (shl32 x 28).toNat = x.toNat % 16 * 2^28 := by
  rw [shl32,toNat_ofNat_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),Nat.shiftLeft_eq]
  change x.toNat * 2^28 % 2^32 = _
  omega

theorem shr4 (x : UInt64) : (shrw 32 x 4).toNat = x.toNat % 2^32 / 16 := by
  rw [shrw_toNat,Nat.shiftRight_eq_div_pow]
  rfl

theorem join_nat (x y : UInt64) :
    (join x y).toNat = x.toNat % 16 * 2^28 + y.toNat % 2^32 / 16 := by
  rw [join,low32_toNat,UInt64.toNat_or,shl28,shr4,← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]
  omega

variable {p : ℕ}

/-- Output word `i` below the top is word `i` of the quotient by `2^36`. -/
theorem join_word (p i : ℕ) :
    join (u (Fixed.word p (i+2))) (u (Fixed.word p (i+1))) = u (Fixed.word (p / 2^36) i) := by
  apply UInt64.toNat_inj.mp
  rw [join_nat,word_nat,word_nat,word_nat]
  unfold Fixed.word
  rw [Nat.div_div_eq_div_mul,
    show (2:ℕ)^36 * 2^(32*i) = 2^(32*(i+1)) * 16 by ring,
    show (2:ℕ)^(32*(i+2)) = 2^(32*(i+1)) * 2^32 by ring,
    ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  generalize p / 2^(32*(i+1)) = q
  omega

/-- The top output word for a product below `2^266`. -/
theorem crown_word (h : p < 2^266) :
    crown (u (p / 2^256)) (u (Fixed.word p 8)) = u (Fixed.word (p / 2^36) 7) := by
  have small : p / 2^256 / 2^4 < 64 := by omega
  have none : p / 2^256 / 2^4 % 2^32 &&& 4026531840 = 0 := by
    generalize p / 2^256 / 2^4 = q at small
    interval_cases q <;> rfl
  apply UInt64.toNat_inj.mp
  rw [crown,low32_toNat,UInt64.toNat_or,low32_toNat,UInt64.toNat_and,low32_toNat,
    shr_nat _ _ 4 rfl (by decide),shr4,word_nat,word_nat,toNat_ofNat_lt (by omega)]
  change (((p / 2^256 / 2^4 % 2^32 &&& 4026531840) % 2^32 |||
    Fixed.word p 8 % 2^32 / 16) % 2^32) = _
  rw [none]
  unfold Fixed.word
  norm_num
  omega

/-- The discarded 36 bits of a product divisible by `2^144` are zero. -/
theorem exact_word (h : p % 2^144 = 0) :
    exact (u (Fixed.word p 0)) (u (Fixed.word p 1)) ≠ 0 := by
  have h₀ : Fixed.word p 0 = 0 := by unfold Fixed.word; omega
  have h₁ : Fixed.word p 1 = 0 := by unfold Fixed.word; omega
  rw [h₀,h₁]
  decide

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
