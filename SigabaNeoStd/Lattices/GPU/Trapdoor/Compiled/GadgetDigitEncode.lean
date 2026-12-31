import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertWords

/-!
# Binary64 encoding of the weighted digit remainder

A reachable magnitude is below 2^41 before multiplication by the digit
weight. Shifting it by up to 30 places changes only its exponent. This
also makes the normalized low 64 bits zero at the sticky-bit test.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

open Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open Double Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp convertOp_of)
open LiftConvert (round_word rint_shift rint_scale)

set_option exponentiation.threshold 2048


variable {n d : ℕ}

def mantissa (n : ℕ) := n * 2^(52 - n.log2)
def significand (n : ℕ) := mantissa n * 2^11
def count (n d : ℕ) := 127 - (n.log2 + d)
def raw (n : ℕ) := 1085 * 2^52 + mantissa n
def magnitude (n d : ℕ) := (n.log2 + d + 1022) * 2^52 + mantissa n

def word (neg : Bool) (n d : ℕ) :=
  if n = 0 then 0 else f64.sign neg + magnitude n d

theorem bits (hn : 0 < n) (small : n < 2^41) : n.log2 < 41 :=
  (Nat.log2_lt hn.ne').mpr small

theorem mantissa_range (hn : 0 < n) (small : n < 2^41) :
    2^52 ≤ mantissa n ∧ mantissa n < 2^53 := by
  have := bits hn small
  have lo := Nat.mul_le_mul_right (2^(52-n.log2)) (Nat.log2_self_le hn.ne')
  have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n))
    (by positivity : 0 < 2^(52-n.log2))
  rw [← Nat.pow_add,show n.log2 + (52-n.log2) = 52 by omega] at lo
  rw [← Nat.pow_add,show n.log2+1 + (52-n.log2) = 53 by omega] at hi
  exact ⟨lo,hi⟩

theorem significand_range (hn : 0 < n) (small : n < 2^41) :
    2^63 ≤ significand n ∧ significand n < 2^64 := by
  have := mantissa_range hn small
  unfold significand
  omega

theorem weighted_lt (small : n < 2^41) (hd : d ≤ 30) : n * 2^d < 2^71 := by
  have le : 2^d ≤ 2^30 := Nat.pow_le_pow_right (by decide) hd
  have e := Nat.mul_lt_mul_of_lt_of_le' small le (by positivity)
  exact e

theorem order (hn : 0 < n) (d : ℕ) : (n * 2^d).log2 = n.log2 + d := by
  apply (Nat.log2_eq_iff (by positivity : n * 2^d ≠ 0)).mpr
  rw [Nat.pow_add,show n.log2+d+1 = n.log2+1+d by omega,Nat.pow_add]
  exact ⟨Nat.mul_le_mul_right _ (Nat.log2_self_le hn.ne'),
    Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity)⟩

theorem normalized (hn : 0 < n) (small : n < 2^41) (hd : d ≤ 30) :
    n * 2^d * 2^count n d = significand n * 2^64 := by
  have := bits hn small
  rw [significand,mantissa,Nat.mul_assoc,← Nat.pow_add,Nat.mul_assoc,← Nat.pow_add,
    Nat.mul_assoc,← Nat.pow_add]
  congr 2
  unfold count
  omega

theorem raw_eq (hn : 0 < n) (small : n < 2^41) :
    (convertOp .rn).unspec [significand n] = none ∧
    (convertOp .rn).apply [significand n] = raw n := by
  have b := significand_range hn small
  have a := mantissa_range hn small
  have r := round_word false (n := significand n) (a := 63) (s := mantissa n)
    (by omega) ((Nat.log2_eq_iff (by omega)).mpr b) (by decide)
    (by
      rw [show ((0:ℤ) - ((63:ℕ):ℤ) + 52) = -((11:ℕ):ℤ) by norm_num,
        rint_shift false (show 2^11 ∣ significand n from dvd_mul_left _ _),
        significand,Nat.mul_div_cancel _ (by decide)]) a.2.le
  rw [show f64.sign false = 0 by rfl,Nat.zero_add] at r
  exact convertOp_of b.2 r

theorem magnitude_lt (hn : 0 < n) (small : n < 2^41) (hd : d ≤ 30) :
    magnitude n d < 2^63 := by
  have := mantissa_range hn small
  have := bits hn small
  unfold magnitude
  omega

theorem sign_eq (neg : Bool) : f64.sign neg = if neg then 2^63 else 0 := by
  cases neg <;> decide +kernel

theorem word_lt (neg : Bool) (small : n < 2^41) (hd : d ≤ 30) :
    word neg n d < 2^64 := by
  rw [word,sign_eq]
  by_cases h : n = 0
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]
    have := magnitude_lt (by omega) small hd
    split <;> omega

private theorem scaled (neg : Bool) (hn : 0 < n) (small : n < 2^41) (d : ℕ) :
    Mode.rn.rint neg (n*2^d) 1 ((0:ℤ) - ((n.log2+d : ℕ):ℤ) + 52) = mantissa n := by
  have := bits hn small
  by_cases le : n.log2+d ≤ 52
  · rw [show ((0:ℤ) - ((n.log2+d : ℕ):ℤ) + 52) =
        ((52-(n.log2+d) : ℕ):ℤ) by omega,rint_scale,Nat.mul_assoc,← Nat.pow_add,
        show d+(52-(n.log2+d)) = 52-n.log2 by omega]
    rfl
  · have e : n*2^d = mantissa n * 2^(n.log2+d-52) := by
      rw [mantissa,Nat.mul_assoc,← Nat.pow_add,show 52-n.log2+(n.log2+d-52) = d by omega]
    rw [show ((0:ℤ) - ((n.log2+d : ℕ):ℤ) + 52) =
        -((n.log2+d-52 : ℕ):ℤ) by omega,e,
      rint_shift neg (dvd_mul_left _ _),Nat.mul_div_cancel _ (by positivity)]

theorem word_spec (neg : Bool) (small : n < 2^41) (hd : d ≤ 30)
    (zero : n = 0 → neg = false) :
    Represents neg (word neg n d) (n * 2^d : ℕ) := by
  rcases Nat.eq_zero_or_pos n with h|hn
  · subst n
    rw [zero rfl,word,ite_eq_left rfl]
    exact ⟨0,-1074,by decide +kernel,by simp⟩
  have h : InRange (((n*2^d : ℕ):ℝ) * 2^(0:ℤ)) := by
    rw [zpow_zero,mul_one]
    have l : (1:ℝ) ≤ (n*2^d : ℕ) := by exact_mod_cast (by positivity : 0 < n*2^d)
    have u : ((n*2^d : ℕ):ℝ) < 2^71 := by exact_mod_cast weighted_lt small hd
    exact .inr ⟨(div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans l,
      u.le.trans (pow_le_pow_right₀ (by norm_num) (by decide))⟩
  obtain ⟨w,e,r⟩ := round_shift neg (n*2^d) 0 (a := n) (b := (d:ℤ))
    (by omega) (by simp) h
  have a := bits hn small
  rw [round_word neg (by positivity) (order hn d) (by omega) (scaled neg hn small d)
    (mantissa_range hn small).2.le] at e
  cases e
  rw [zpow_zero,mul_one] at r
  rw [word,ite_eq_right hn.ne']
  exact r

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
