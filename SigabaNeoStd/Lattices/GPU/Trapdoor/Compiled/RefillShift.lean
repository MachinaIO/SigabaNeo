import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillKernel

/-!
# Word pairs of the shifted comparison operand

For a base other than two the leader compares the accumulator shifted right
by `Decision.shift`. The compiled code joins two adjacent 32-bit words in
a 64-bit register and shifts the pair. Only the low half of the result is
a word of the operand. The high half keeps bits of the next word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Pair
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open DecisionFirst (word_low word_nat)

variable {X k s : ℕ}

/-- A zero-extended accumulator word. -/
def half (X k : ℕ) : UInt64 := low32 (u (Fixed.word X k))

/-- Words `k` and `k+1` joined by a bit-field insertion. -/
def pair (X k : ℕ) : UInt64 := insert64 (half X (k+1)) (half X k) 32 32

/-- The same pair joined by a shift and a disjunction. -/
def glue (X k : ℕ) : UInt64 := shl64 (half X (k+1)) 32 ||| half X k

/-- A pair shifted right by the scale of the base. -/
def cut (p : UInt64) (s : ℕ) : UInt64 := shrw 64 p (u s)

theorem half_nat (X k : ℕ) : (half X k).toNat = Fixed.word X k := word_low X k

theorem two_words (X k : ℕ) :
    2^32*Fixed.word X (k+1) + Fixed.word X k = X / 2^(32*k) % 2^64 := by
  unfold Fixed.word
  rw [show 32*(k+1) = 32*k+32 by ring,pow_add,← Nat.div_div_eq_div_mul]
  generalize X / 2^(32*k) = y
  omega

theorem pair_nat (X k : ℕ) : (pair X k).toNat = X / 2^(32*k) % 2^64 := by
  have h₁ := Fixed.word_lt X (k+1)
  have h₀ := Fixed.word_lt X k
  rw [← two_words]
  unfold pair
  change (UInt64.ofNat (joinBits 32 (half X (k+1)).toNat (half X k).toNat % 2^64)).toNat = _
  rw [half_nat,half_nat,joinBits,Nat.mod_eq_of_lt h₀,
    toNat_ofNat_lt (Nat.mod_lt _ (by decide)),Nat.mod_eq_of_lt (by omega)]

theorem glue_eq (X k : ℕ) : glue X k = pair X k := by
  have h₁ := Fixed.word_lt X (k+1)
  have h₀ := Fixed.word_lt X k
  apply UInt64.toNat_inj.mp
  rw [pair_nat,← two_words,glue,UInt64.toNat_or,half_nat]
  have sh : (shl64 (half X (k+1)) 32).toNat = 2^32*Fixed.word X (k+1) := by
    unfold shl64
    rw [half_nat,show Nat.min ((32:UInt64).toNat % 2^32) 64 = 32 by decide,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega),toNat_ofNat_lt (by omega),Nat.mul_comm]
  rw [sh]
  exact (Nat.two_pow_add_eq_or_of_lt h₀ _).symm

/-- The low half of a shifted pair is a word of the shifted accumulator. -/
theorem cut_word (hs : s ≤ 32) (X k : ℕ) :
    (cut (pair X k) s).toNat % 2^32 = Fixed.word (X / 2^s) k := by
  have e : (cut (pair X k) s).toNat = X / 2^(32*k) % 2^64 / 2^s := by
    unfold cut
    rw [shrw_toNat,pair_nat,toNat_ofNat_lt (by omega),Nat.mod_mod,
      Nat.mod_eq_of_lt (show s < 2^32 by omega),
      show Nat.min s 64 = s from Nat.min_eq_left (by omega),Nat.shiftRight_eq_div_pow]
  have split : (2:ℕ)^64 = 2^s*2^(64-s) := by rw [← pow_add];congr 1;omega
  rw [e,Fixed.word,split,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)),Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,Nat.mul_comm]

/-- Masking a shifted pair gives the zero-extended word. -/
theorem cut_mask (hs : s ≤ 32) (X k : ℕ) :
    cut (pair X k) s &&& 4294967295 = low32 (u (Fixed.word (X / 2^s) k)) := by
  apply UInt64.toNat_inj.mp
  rw [word_low,← cut_word hs,UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- Truncating a shifted pair gives the word itself. -/
theorem cut_low (hs : s ≤ 32) (X k : ℕ) :
    low32 (cut (pair X k) s) = u (Fixed.word (X / 2^s) k) := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,cut_word hs,word_nat]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Pair
