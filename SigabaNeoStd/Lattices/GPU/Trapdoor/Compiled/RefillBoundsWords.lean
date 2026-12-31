import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAddWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSubWords

/-!
# Word arithmetic of the interval endpoints in decision_refill_kernel

Instructions 879 to 922 add the contracted width, the lower endpoint and the constant 256
with one 64-bit accumulator per word. Instructions 969 to 998 subtract 256 from the lower
endpoint with a sign-extended borrow. Both chains zero-extend every input word, and they
agree with the chains of decision_first_kernel.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open DecisionFirst

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

variable {x d k : ℕ}

/-- A register that holds one word is its own zero extension. -/
theorem word_id (x k : ℕ) : low32 (u (Fixed.word x k)) = u (Fixed.word x k) :=
  UInt64.toNat_inj.mp ((word_low x k).trans (word_nat x k).symm)

/-- The endpoint words are words 2 to 9 of the eleven-word accumulator. -/
theorem word_drop (a k : ℕ) : Fixed.word (a / 2^64) k = Fixed.word a (k+2) := by
  unfold Fixed.word
  rw [Nat.div_div_eq_div_mul,← pow_add,show 64+32*k = 32*(k+2) by ring]

/-- The accumulator of word `k` of `x + d + 256`. -/
def sumAcc (x d : ℕ) : ℕ → UInt64
  | 0 => low32 (u (Fixed.word x 0)) + low32 (u (Fixed.word d 0)) + 256
  | k+1 => shrw 64 (sumAcc x d k) 32 + low32 (u (Fixed.word x (k+1))) +
      low32 (u (Fixed.word d (k+1)))

/-- The top word of the sum, in 32-bit arithmetic. -/
def sumTop (x d : ℕ) : UInt64 :=
  low32 (u (Fixed.word d 7) + low32 (u (Fixed.word x 7) + low32 (shrw 64 (sumAcc x d 6) 32)))

theorem sumAcc_eq (x d : ℕ) : ∀ k, sumAcc x d k = addAcc x d k
  | 0 => rfl
  | k+1 => by
    rw [sumAcc,addAcc,sumAcc_eq x d k]
    split
    · rfl
    · rw [word_id]

/-- The low half of each accumulator is the matching word of the upper endpoint. -/
theorem sumAcc_word (x d k : ℕ) : low32 (sumAcc x d k) = u (Fixed.word (x+d+256) k) := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,sumAcc_eq,addAcc_nat,word_nat,addNat_word]

/-- Register 778 keeps accumulator 6, whose low half is word 6 of the upper endpoint. -/
theorem sumAcc_low (x d : ℕ) : sumAcc x d 6 &&& 4294967295 = u (Fixed.word (x+d+256) 6) := by
  rw [sumAcc_eq,addAcc_low]

/-- Register 782 holds word 7 of the upper endpoint. -/
theorem sumTop_eq (x d : ℕ) : sumTop x d = u (Fixed.word (x+d+256) 7) := by
  rw [sumTop,sumAcc_eq]
  exact addTop_eq x d

/-- The accumulator of word `k` of `x - 256`. -/
def lowAcc (x : ℕ) : ℕ → UInt64
  | 0 => low32 (u (Fixed.word x 0)) + 18446744073709551360
  | k+1 => low32 (u (Fixed.word x (k+1))) + ext (lowAcc x k)

/-- The top word of the difference, in 32-bit arithmetic. -/
def lowTop (x : ℕ) : UInt64 :=
  low32 (u (Fixed.word x 7) - low32 (shrw 64 (lowAcc x 6) 63))

theorem lowAcc_eq (x : ℕ) : ∀ k, lowAcc x k = subAcc x k
  | 0 => rfl
  | k+1 => by
    rw [lowAcc,subAcc,lowAcc_eq x k]
    split
    · rfl
    · rw [word_id]

/-- The low half of each accumulator is the matching word of the difference. -/
theorem lowAcc_word (hx : 256 ≤ x) (k : ℕ) :
    low32 (lowAcc x k) = u (Fixed.word (x-256) k) := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,lowAcc_eq,word_nat]
  cases k with
  | zero => exact sub_word_zero hx
  | succ k => exact sub_word hx k

/-- Register 795 holds word 7 of the difference. -/
theorem lowTop_eq (hx : 256 ≤ x) : lowTop x = u (Fixed.word (x-256) 7) := by
  rw [lowTop,lowAcc_eq]
  exact subTop_eq hx

/-- Every word of a difference that saturates at zero is zero. -/
theorem zero_word (hx : x < 256) (k : ℕ) : (0 : UInt64) = u (Fixed.word (x-256) k) := by
  rw [Nat.sub_eq_zero_of_le hx.le]
  simp [Fixed.word]

/-! ## Operand words taken from wider registers

For a base other than two a word of the lower endpoint is the low half of a
64-bit register. The chains then mask the register where base two extends a
32-bit one. -/

/-- The accumulators of the sum for given zero-extended operand words. -/
def sumAccW (z : ℕ → UInt64) (d : ℕ) : ℕ → UInt64
  | 0 => z 0 + low32 (u (Fixed.word d 0)) + 256
  | k+1 => shrw 64 (sumAccW z d k) 32 + z (k+1) + low32 (u (Fixed.word d (k+1)))

theorem sumAccW_eq {z : ℕ → UInt64} (hz : ∀ k < 7, z k = low32 (u (Fixed.word x k))) :
    ∀ k < 7, sumAccW z d k = sumAcc x d k
  | 0, h => by rw [sumAccW,sumAcc,hz 0 h]
  | k+1, h => by rw [sumAccW,sumAcc,sumAccW_eq hz k (by omega),hz (k+1) h]

theorem sumAccW_word {z : ℕ → UInt64} (hz : ∀ k < 7, z k = low32 (u (Fixed.word x k)))
    (k : ℕ) (hk : k < 7) : low32 (sumAccW z d k) = u (Fixed.word (x+d+256) k) := by
  rw [sumAccW_eq hz k hk,sumAcc_word]

/-- The top word of the sum when word 7 is the low half of `t`. -/
theorem sumTopW {z : ℕ → UInt64} {t : UInt64}
    (hz : ∀ k < 7, z k = low32 (u (Fixed.word x k))) (ht : low32 t = u (Fixed.word x 7)) :
    low32 (u (Fixed.word d 7) + low32 (low32 t + low32 (shrw 64 (sumAccW z d 6) 32))) =
      u (Fixed.word (x+d+256) 7) := by
  rw [ht,sumAccW_eq hz 6 (by decide)]
  exact sumTop_eq x d

/-- The accumulators of the difference for given zero-extended operand words. -/
def lowAccW (z : ℕ → UInt64) : ℕ → UInt64
  | 0 => z 0 + 18446744073709551360
  | k+1 => z (k+1) + ext (lowAccW z k)

theorem lowAccW_eq {z : ℕ → UInt64} (hz : ∀ k < 7, z k = low32 (u (Fixed.word x k))) :
    ∀ k < 7, lowAccW z k = lowAcc x k
  | 0, h => by rw [lowAccW,lowAcc,hz 0 h]
  | k+1, h => by rw [lowAccW,lowAcc,lowAccW_eq hz k (by omega),hz (k+1) h]

/-- Adding the sign extension of a borrow agrees with subtracting its top bit. -/
theorem borrow_low (t a : UInt64) :
    low32 (t + ext a) = low32 (low32 t - low32 (shrw 64 a 63)) := by
  have ha := a.toNat_lt
  have ht := t.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,low32_toNat,UInt64.toNat_add,UInt64.toNat_sub,low32_toNat,low32_toNat,
    shrw_toNat,ext_nat,show Nat.min ((63:UInt64).toNat % 2^32) 64 = 63 by decide,
    Nat.shiftRight_eq_div_pow]
  split <;> omega

/-- The top word of the difference when word 7 is the low half of `t`. -/
theorem lowTopW {z : ℕ → UInt64} {t : UInt64} (hx : 256 ≤ x)
    (hz : ∀ k < 7, z k = low32 (u (Fixed.word x k))) (ht : low32 t = u (Fixed.word x 7)) :
    low32 (t + ext (lowAccW z 6)) = u (Fixed.word (x-256) 7) := by
  rw [borrow_low,ht,lowAccW_eq hz 6 (by decide)]
  exact lowTop_eq hx

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
