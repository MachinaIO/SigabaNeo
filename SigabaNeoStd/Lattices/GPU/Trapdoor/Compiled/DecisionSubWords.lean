import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLocal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd

/-!
# The borrow chain that subtracts the rounding constant 256

Instructions 528 to 557 of decision_first_kernel subtract 256 from an eight-word value, from
the least significant word up. Each word has a 64-bit accumulator, and an arithmetic shift
by 63 turns its sign into the borrow of the next word. `subAcc x k` is accumulator `k` and
its low half is word `k` of `x - 256` whenever `256 ≤ x`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

/-- The arithmetic shift of a 64-bit value by 63: zero, or all ones for a set sign bit. -/
def ext (v : UInt64) : UInt64 := if v.toNat < 2^63 then 0 else 18446744073709551615

theorem ext_nat (v : UInt64) :
    (ext v).toNat = if v.toNat < 2^63 then 0 else 2^64-1 := by
  unfold ext
  split <;> rfl

theorem ext_apply (v : UInt64) :
    (AluOp.shr 64 true).apply [v.toNat,(63:UInt64).toNat] = (ext v).toNat := by
  have hv := v.toNat_lt
  rw [ext_nat]
  change ofInt 64 (Lachesis.toInt 64 v.toNat / 2^63) = _
  unfold ofInt Lachesis.toInt
  split <;> split <;> omega

/-- The accumulator of word `k`. Words 0 to 3 are zero-extended by the kernel, words 4 to 6
are read from registers that already hold 64-bit values. -/
def subAcc (x : ℕ) : ℕ → UInt64
  | 0 => low32 (u (Fixed.word x 0)) + 18446744073709551360
  | k+1 => (if k < 3 then low32 (u (Fixed.word x (k+1))) else u (Fixed.word x (k+1))) +
      ext (subAcc x k)

/-- The top word: word 7 minus the borrow out of accumulator 6, in 32-bit arithmetic. -/
def subTop (x : ℕ) : UInt64 :=
  low32 (u (Fixed.word x 7) - low32 (shrw 64 (subAcc x 6) 63))

theorem pow_gt (k : ℕ) : 2^32 ≤ 2^(32*(k+1)) :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- The low `k+2` words are below 256 exactly when the low `k+1` words are and the next
word is zero. -/
theorem low_iff (x k : ℕ) :
    x % 2^(32*(k+1+1)) < 256 ↔ x % 2^(32*(k+1)) < 256 ∧ Fixed.word x (k+1) = 0 := by
  have hP := pow_gt k
  have e : 2^(32*(k+1+1)) = 2^(32*(k+1)) * 2^32 := by rw [← pow_add]; rfl
  unfold Fixed.word
  rw [e,Nat.mod_mul]
  generalize 2^(32*(k+1)) = P at hP ⊢
  generalize x / P % 2^32 = w
  generalize x % P = r
  rcases Nat.eq_zero_or_pos w with rfl|hw
  · simp
  · have := Nat.le_mul_of_pos_right P hw
    constructor
    · intro h
      omega
    · rintro ⟨_,h⟩
      omega

theorem subAcc_zero (x : ℕ) :
    (subAcc x 0).toNat = (Fixed.word x 0 + (2^64-256)) % 2^64 := by
  rw [subAcc,UInt64.toNat_add,word_low]
  rfl

theorem subAcc_step {x k : ℕ} {p : Prop} [Decidable p]
    (h : ext (subAcc x k) = if p then 18446744073709551615 else 0) :
    (subAcc x (k+1)).toNat = (Fixed.word x (k+1) + if p then 2^64-1 else 0) % 2^64 := by
  have e : (if k < 3 then low32 (u (Fixed.word x (k+1))) else u (Fixed.word x (k+1))).toNat =
      Fixed.word x (k+1) := by
    split
    · exact word_low x (k+1)
    · exact word_nat x (k+1)
  rw [subAcc,UInt64.toNat_add,e,h]
  split <;> rfl

/-- The sign of accumulator `k` is the borrow into word `k+1`. -/
theorem ext_acc (x : ℕ) : ∀ k,
    ext (subAcc x k) = if x % 2^(32*(k+1)) < 256 then 18446744073709551615 else 0
  | 0 => by
    have hw := Fixed.word_lt x 0
    have e : x % 2^(32*(0+1)) = Fixed.word x 0 := by simp [Fixed.word]
    rw [e,ext,subAcc_zero]
    by_cases h : Fixed.word x 0 < 256
    · rw [ite_eq_left h,ite_eq_right (by omega)]
    · rw [ite_eq_right h,ite_eq_left (by omega)]
  | k+1 => by
    have hw := Fixed.word_lt x (k+1)
    have hl := low_iff x k
    rw [ext,subAcc_step (ext_acc x k)]
    by_cases h : x % 2^(32*(k+1)) < 256
    · rw [ite_eq_left h]
      by_cases z : Fixed.word x (k+1) = 0
      · rw [ite_eq_left (hl.mpr ⟨h,z⟩),ite_eq_right (by omega)]
      · rw [ite_eq_right (fun a => z (hl.mp a).2),ite_eq_left (by omega)]
    · rw [ite_eq_right h,ite_eq_right (fun a => h (hl.mp a).1),ite_eq_left (by omega)]

theorem subAcc_nat (x k : ℕ) :
    (subAcc x (k+1)).toNat =
      (Fixed.word x (k+1) + if x % 2^(32*(k+1)) < 256 then 2^64-1 else 0) % 2^64 :=
  subAcc_step (ext_acc x k)

/-- A word above the lowest loses the borrow of the words below it. -/
theorem sub_low {x : ℕ} (hx : 256 ≤ x) (k : ℕ) :
    Fixed.word (x-256) (k+1) =
      (Fixed.word x (k+1) + 2^32 - if x % 2^(32*(k+1)) < 256 then 1 else 0) % 2^32 := by
  have hP := pow_gt k
  have hd := Nat.div_add_mod x (2^(32*(k+1)))
  have hr := Nat.mod_lt x (show 0 < 2^(32*(k+1)) by positivity)
  unfold Fixed.word
  generalize 2^(32*(k+1)) = P at hP hd hr ⊢
  generalize x / P = q at hd ⊢
  generalize x % P = r at hd hr ⊢
  by_cases h : r < 256
  · rw [ite_eq_left h]
    obtain _|q := q
    · omega
    · rw [Nat.mul_succ] at hd
      have e : x - 256 = (P + r - 256) + P*q := by omega
      rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega)]
      omega
  · rw [ite_eq_right h]
    have e : x - 256 = (r - 256) + P*q := by omega
    rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega)]
    omega

/-- The low half of accumulator 0 is word 0 of the difference. -/
theorem sub_word_zero {x : ℕ} (hx : 256 ≤ x) :
    (subAcc x 0).toNat % 2^32 = Fixed.word (x-256) 0 := by
  rw [subAcc_zero]
  simp only [Fixed.word,Nat.mul_zero,pow_zero,Nat.div_one]
  omega

/-- The low half of a later accumulator is the matching word of the difference. -/
theorem sub_word {x : ℕ} (hx : 256 ≤ x) (k : ℕ) :
    (subAcc x (k+1)).toNat % 2^32 = Fixed.word (x-256) (k+1) := by
  have hw := Fixed.word_lt x (k+1)
  rw [subAcc_nat,sub_low hx]
  split <;> omega

/-- Register 457 holds word 6 of the difference. -/
theorem subAcc_low {x : ℕ} (hx : 256 ≤ x) :
    subAcc x 6 &&& 4294967295 = u (Fixed.word (x-256) 6) := by
  apply UInt64.toNat_inj.mp
  rw [and_nat,word_nat,sub_word hx 5]

/-- Register 458 holds word 7 of the difference. -/
theorem subTop_eq {x : ℕ} (hx : 256 ≤ x) : subTop x = u (Fixed.word (x-256) 7) := by
  have h6 := Fixed.word_lt x 6
  have h7 := Fixed.word_lt x 7
  have hl := low_iff x 5
  have e6 : Fixed.word x (5+1) = Fixed.word x 6 := rfl
  have e7 : Fixed.word x (6+1) = Fixed.word x 7 := rfl
  apply UInt64.toNat_inj.mp
  rw [subTop,low32_toNat,UInt64.toNat_sub,low32_toNat,shr_nat _ _ 63 rfl (by decide),
    subAcc_nat x 5,word_nat,word_nat,sub_low hx 6]
  by_cases h : x % 2^(32*(5+1)) < 256
  · rw [ite_eq_left h]
    by_cases z : Fixed.word x (5+1) = 0
    · rw [ite_eq_left (hl.mpr ⟨h,z⟩)]
      omega
    · rw [ite_eq_right (fun a => z (hl.mp a).2)]
      omega
  · rw [ite_eq_right h,ite_eq_right (fun a => h (hl.mp a).1)]
    omega

/-- Register 459 holds word 7 of the difference in the high half. -/
theorem subTop_high {x : ℕ} (hx : 256 ≤ x) :
    shl64 (low32 (subTop x)) 32 = u (Fixed.word (x-256) 7 * 2^32) := by
  have h := Fixed.word_lt (x-256) 7
  apply UInt64.toNat_inj.mp
  rw [subTop_eq hx,shl64,low32_toNat,word_nat,Nat.mod_eq_of_lt h,
    show Nat.min ((32:UInt64).toNat % 2^32) 64 = 32 from rfl,Nat.shiftLeft_eq,
    toNat_ofNat_lt (Nat.mod_lt _ (by decide)),toNat_ofNat_lt (by omega)]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
