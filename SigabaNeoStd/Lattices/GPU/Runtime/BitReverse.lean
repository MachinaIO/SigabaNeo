import SigabaNeoStd.Lattices.GPU.Runtime.BitOps
import SigabaNeoStd.GPU.PTX.Block.Leading
import SigabaNeoStd.GPU.PTX.Block.Eval
import SigabaNeoStd.Lattices.NTT.Levels

namespace SigabaNeo.Lattices.GPU.Runtime.BitReverse
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3300000

/-! Decode the exact bit-reversal convention used in evaluation order.
The degree may be one; the leading-zero count then consumes the entire word. -/

open DoubleWord Reduction Regs BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {n k x i : ℕ}

theorem bit (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (ofBits n f).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih =>
    have step : ofBits (n+1) f = 2^n*(f n).toNat+ofBits n f := by
      unfold ofBits
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      cases f n <;> simp [Nat.add_comm]
    rw [step,Nat.testBit_two_pow_mul_add _ (PtxSym.Block.ofBits_lt n f)]
    by_cases h : i < n
    · simp [h,ih,Nat.lt_succ_of_lt h]
    rw [ite_eq_right h]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with rfl|e
    · cases f n <;> simp
    · have b : (f n).toNat < 2^(i-n) :=
        lt_of_lt_of_le (show (f n).toNat < 2^1 by cases f n <;> decide)
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow b,show ¬ i < n+1 by omega]

theorem revBit (hx : x < 2^k) (hi : i < k) :
    (reverseBits k x).testBit i = x.testBit (k-1-i) := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    rw [reverseBits,Nat.succ_sub_one]
    rw [pow_succ' 2 k] at hx
    split
    · rename_i small
      cases i with
      | zero =>
        rw [Nat.sub_zero,Nat.testBit_lt_two_pow small]
        simp [Nat.testBit_eq_decide_div_mod_eq]
      | succ i =>
        rw [Nat.testBit_add_one,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          ih small (by omega),show k-1-i = k-(i+1) by omega]
    · rename_i large
      have b : x-2^k < 2^k := by omega
      have a : x = 2^k * 1 + (x-2^k) := by omega
      conv => rhs;rw [a,Nat.testBit_two_pow_mul_add _ b]
      cases i with
      | zero =>
        simp [Nat.testBit_eq_decide_div_mod_eq]
      | succ i =>
        rw [Nat.testBit_add_one,Nat.mul_add_div (by decide : 0 < 2),
          show 1/2 = (0:ℕ) from rfl,Nat.add_zero,ih b (by omega),
          ite_eq_left (by omega),show k-1-i = k-(i+1) by omega]

def rev (n j : ℕ) := reverseBits n.log2 j
def count (n : ℕ) := AluOp.apply (.cvt 32 64 false)
  [IntOp.extend (AluOp.apply (.clz 64) [plus n (B-1)])]

private theorem ext_raw (a : ℕ) : AluOp.apply (.cvt 64 32 false) [a] = IntOp.extend a := rfl
theorem count_raw (n : ℕ) :
    AluOp.apply (.cvt 32 64 false) [AluOp.apply (.cvt 64 32 false)
      [AluOp.apply (.clz 64) [AluOp.apply (.add 64) [n,18446744073709551615]]]] =
        BitReverse.count n := by
  have x : AluOp.apply (.add 64) [n,18446744073709551615] = plus n (B-1) := rfl
  rw [x,ext_raw,BitReverse.count]

def reverse (n j : ℕ) := shr (AluOp.apply (.brev 64) [j]) (count n)
def order (n j : ℕ) :=
  let a := AluOp.apply (.or 64) [scaled (reverse n j) 1,1]
  IntOp.choose 1 a (AluOp.apply (.setp .eq 64 true) [n,1])

theorem log_pred (k : ℕ) : (2^(k+1)-1:ℕ).log2 = k := by
  have pos := Nat.two_pow_pos k
  have p : 0 < (2^(k+1)-1:ℕ) := by rw [pow_succ];omega
  have a : (2^(k+1)-1:ℕ).log2 < k+1 := (Nat.log2_lt p.ne').mpr (by omega)
  have b := mt (Nat.log2_lt (k:=k) p.ne').mp (show ¬ (2^(k+1)-1:ℕ) < 2^k by
    rw [pow_succ];omega)
  omega

theorem count_eq (lim : 2^k < B) : count (2^k) = 64-k := by
  have p := Nat.two_pow_pos k
  have e : plus (2^k) (B-1) = 2^k-1 := by rw [plus_eq];unfold base;omega
  have c : AluOp.apply (.clz 64) [2^k-1] = 64-k := by
    cases k with
    | zero => decide
    | succ k =>
      rw [IntOp.leading (by rw [pow_succ];omega) (show 2^(k+1)-1 < B by omega),
        log_pred,show 64-1-(k:ℕ) = 64-(k+1) by omega]
  rw [count,e,c,IntOp.extend_eq (by omega)]
  change (64-k)%B%2^32 = _
  omega

theorem reverse_eq (lim : 2^k < B) (hi : i < 2^k) :
    reverse (2^k) i = reverseBits k i := by
  have kb : k < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp lim
  have br : AluOp.apply (.brev 64) [i] < B :=
    PtxSym.Block.ofBits_lt 64 (fun j => i.testBit (64-1-j))
  rw [reverse,count_eq lim,shr_eq br (by omega)]
  change (ofBits 64 (fun j => i.testBit (64-1-j)))/2^(64-k) = _
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow,bit]
  by_cases hj : j < k
  · rw [revBit hi hj,decide_eq_true (show j+(64-k) < 64 by omega),Bool.true_and]
    congr 1;omega
  · rw [decide_eq_false (show ¬ j+(64-k) < 64 by omega),
      Nat.testBit_lt_two_pow ((reverse_lt k i).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)))]
    rfl

theorem rev_eq (pow : 2^n.log2 = n) (lim : n < B) (hi : i < n) :
    reverse n i = rev n i := by
  have b : 2^n.log2 < B := pow.trans_lt lim
  have e := reverse_eq b (show i < 2^n.log2 by rwa [pow])
  rw [pow] at e
  exact e

theorem rev_lt (pow : 2^n.log2 = n) (i : ℕ) : rev n i < n :=
  (reverse_lt n.log2 i).trans_eq pow

theorem order_eq (pow : 2^n.log2 = n) (lim : 2*n < B) (hi : i < n) :
    order n i = 2*rev n i+1 := by
  have b : n < B := by omega
  have r := rev_lt pow i
  rw [order,eq64 b (by decide),IntOp.choose_eq,rev_eq pow b hi,scaled_eq (by decide)]
  split
  · rename_i e
    simp only [decide_eq_true_eq] at e
    omega
  · rw [Nat.mod_eq_of_lt (show rev n i * 2^1 < B by omega),Nat.mul_comm]
    change ((2^1 * rev n i) ||| 1)%B = _
    rw [← Nat.two_pow_add_eq_or_of_lt (show 1 < 2^1 by decide),
      Nat.mod_eq_of_lt (by omega),pow_one]

end SigabaNeo.Lattices.GPU.Runtime.BitReverse
