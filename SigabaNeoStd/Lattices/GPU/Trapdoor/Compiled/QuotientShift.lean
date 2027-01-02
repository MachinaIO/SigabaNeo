import SigabaNeoStd.GPU.PTX.Block.Fields
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-! # One, two and six shifts of a 384-bit unsigned word -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


set_option exponentiation.threshold 1024
variable {i k : ℕ}

theorem value (d : ℕ) {j : ℕ} (hj : j ≤ 5) (hm : i < 11) :
    Fixed.word (2^(j+1)*d) (i+1) =
      (2*Fixed.word (2^j*d) (i+1) + Fixed.word d i / 2^(31-j) % 2) % 2^32 := by
  unfold Fixed.word
  interval_cases j <;> interval_cases i <;> omega

theorem alu_join {a w : ℕ} (hw : w < 2^32) :
    (AluOp.or 32).apply [(AluOp.shr 32 false).apply [w,31],(AluOp.shl 32).apply [a,1]] =
      (2*a + w / 2^31 % 2) % 2^32 := by
  have carry : w / 2^31 < 2^1 := by omega
  have left : a <<< 1 % 2^32 = 2^1 * (a % 2^31) := by
    rw [Nat.shiftLeft_eq]
    omega
  change ((w % 2^32) >>> 31 ||| a <<< 1 % 2^32) % 2^32 = _
  rw [Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow,left,Nat.lor_comm,
    ← Nat.two_pow_add_eq_or_of_lt carry]
  omega

theorem alu_insert {a w n : ℕ} (hw : w < 2^32) (hn : n ≤ 31) :
    (AluOp.bfi 32).apply [a,(AluOp.and 32).apply [(AluOp.shr 32 false).apply [w,n],1],1,31] =
      (2*a + w / 2^n % 2) % 2^32 := by
  have bit : (AluOp.and 32).apply [(AluOp.shr 32 false).apply [w,n],1] = w / 2^n % 2 := by
    change ((w % 2^32) >>> Nat.min (n % 2^32) 32 &&& 1) % 2^32 = _
    have small : Nat.min n 32 = n := by
      change (if n ≤ 32 then n else 32) = n
      rw [ite_eq_left (by omega)]
    rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by omega : n < 2^32),small,
      Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
    omega
  rw [bit]
  have e : 2*a + w / 2^n % 2 = joinBits 1 a (w / 2^n % 2) := by
    unfold joinBits
    omega
  rw [e]
  refine restoreBits _ _ 32 fun i hi => ?_
  rw [joinBits_test]
  by_cases h : i < 1
  · have : i = 0 := by omega
    subst i
    simp
  · have : (1 % 256 ≤ i ∧ i < 1 % 256 + 31 % 256) := by omega
    simp [this,h]


def shift (k x : ℕ) := (Fixed.shl 12)^[k] x

theorem mod_word (x : ℕ) (hi : i < 12) :
    Fixed.word (x%2^384) i = Fixed.word x i := by
  unfold Fixed.word
  interval_cases i <;> omega

theorem word_shift (x k : ℕ) (hi : i < 12) :
    Fixed.word (shift k x) i = Fixed.word (2^k*x) i := by
  have a : shift k x % 2^384 = 2^k*x % 2^384 := by
    unfold shift
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',Fixed.shl,show 32*12 = 384 from rfl,Nat.mod_mod,
        ← Nat.mul_mod_mod,ih,Nat.mul_mod_mod,pow_succ' 2 j,Nat.mul_assoc]
  rw [← mod_word _ hi,a,mod_word _ hi]

def low (x k : ℕ) := (AluOp.shl 32).apply [Fixed.word x 0,k]

theorem low_eq (x k : ℕ) (hk : k ≤ 6) : low x k = Fixed.word (shift k x) 0 := by
  rw [word_shift _ _ (by decide)]
  change (Fixed.word x 0 <<< Nat.min (k%2^32) 32) % 2^32 = _
  rw [Nat.mod_eq_of_lt (by omega : k < 2^32),show Nat.min k 32 = k by change (if k ≤ 32 then k else 32) = k; rw [ite_eq_left (by omega)],Nat.shiftLeft_eq]
  unfold Fixed.word
  interval_cases k <;> omega

def extendWord (lo hi : ℕ) : ℕ → ℕ
  | 0 => (AluOp.or 32).apply [(AluOp.shr 32 false).apply [lo,31],(AluOp.shl 32).apply [hi,1]]
  | j+1 => (AluOp.bfi 32).apply [extendWord lo hi j,
      (AluOp.and 32).apply [(AluOp.shr 32 false).apply [lo,30-j],1],1,31]

theorem extendWord_eq (x : ℕ) (hi : i < 11) (hk : k ≤ 5) :
    extendWord (Fixed.word x i) (Fixed.word x (i+1)) k = Fixed.word (2^(k+1)*x) (i+1) := by
  induction k with
  | zero =>
    rw [extendWord,alu_join (Fixed.word_lt ..),value x (j:=0) (by decide) hi]
    simp
  | succ j ih =>
    rw [extendWord,alu_insert (Fixed.word_lt ..) (by omega),ih (by omega),
      value x hk hi,show 31-(j+1) = 30-j by omega]

theorem high_eq (x : ℕ) (i k : ℕ) (hi : i < 11) (hk : k ≤ 5) :
    extendWord (Fixed.word x i) (Fixed.word x (i+1)) k = Fixed.word (shift (k+1) x) (i+1) :=
  (extendWord_eq x hi hk).trans (word_shift _ _ (by omega)).symm

theorem pos_lt (x : ℕ) (k : ℕ) : shift (k+1) x < 2^384 := by
  rw [shift,Function.iterate_succ_apply',Fixed.shl]
  exact Nat.mod_lt _ (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift
