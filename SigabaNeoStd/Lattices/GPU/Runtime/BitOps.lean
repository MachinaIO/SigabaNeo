import SigabaNeoStd.Lattices.GPU.Runtime.Signed

namespace SigabaNeo.Lattices.GPU.Runtime.BitOps
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

/-! Arithmetic at byte and bit granularity, including a modular Horner step. -/
open DoubleWord Reduction Regs
local notation "B" => (2^64 : ℕ)
variable {x y q i n : ℕ}

theorem leWord (hx : x < B) (hy : y < B) :
    AluOp.apply (.setp .le 64 false) [x,y] = IntOp.bit (decide (x ≤ y)) := by
  simp only [IntOp.bit,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_le]

theorem nzFlag (f : Bool) : AluOp.apply (.setp .ne 64 true) [f.toNat,0] = IntOp.bit f := by
  cases f <;> rfl

theorem eqFlag (b : Bool) :
    AluOp.apply (.setp .eq 64 true) [b.toNat,0] = IntOp.bit (!b) := by cases b <;> rfl

theorem negFlag (b : Bool) :
    AluOp.apply (.not 1) [IntOp.bit b] = IntOp.bit (!b) := by cases b <;> rfl

theorem bool_lt (b : Bool) : b.toNat < B := by cases b <;> decide

theorem flag (b : Bool) :
    IntOp.taken (AluOp.apply (.setp .eq 64 true) [b.toNat,0]) = decide (b = false) := by
  rw [zero64 (bool_lt b)]
  cases b <;> rfl

theorem ne64 (hx : x < B) (hy : y < B) :
    AluOp.apply (.setp .ne 64 true) [x,y] = IntOp.bit (decide (x ≠ y)) := by
  have c : Cmp.ne.on 64 true x y = decide (x ≠ y) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,ne_eq,← not_congr (IntOp.signed64 hx hy)]
    simp [Cmp.on,Cmp.test]
  exact congrArg IntOp.bit c

theorem nonzero (hx : x < B) :
    IntOp.taken (AluOp.apply (.setp .ne 64 true) [x,0]) = decide (x ≠ 0) := by
  rw [ne64 hx (by decide),IntOp.taken_bit]

theorem inc (hx : x+1 < B) : plus x 1 = x+1 :=
  (plus_eq ..).trans (Nat.mod_eq_of_lt hx)

theorem dec (hx : x+1 < B) : plus (x+1) (B-1) = x := by
  rw [plus_eq];unfold base;omega

def shr (x k : ℕ) := AluOp.apply (.shr 64 false) [x,k]
theorem shr_eq (hx : x < B) (hn : n ≤ 64) : shr x n = x/2^n := by
  simp only [shr,AluOp.apply,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show n < 2^32 by omega),Nat.min_eq_left hn,Nat.shiftRight_eq_div_pow]

def mask (x m : ℕ) := AluOp.apply (.and 64) [x,m]
theorem mask_eq (x : ℕ) (hn : n ≤ 64) : mask x (2^n-1) = x%2^n := by
  change (x &&& 2^n-1)%B = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt
    ((Nat.mod_lt _ (by positivity : 0 < 2^n)).trans_le (Nat.pow_le_pow_right (by decide) hn))]

def bitIn (x i : ℕ) :=
  let a := AluOp.apply (.cvt 32 64 false) [i]
  let b := AluOp.apply (.and 32) [a,7]
  let c := AluOp.apply (.shr 32 false) [x,b]
  IntOp.extend (AluOp.apply (.and 32) [c,1])

theorem bitIn_eq (hx : x < 256) (hi : i < B) : bitIn x i = x/2^(i%8)%2 := by
  have m : AluOp.apply (.and 32) [AluOp.apply (.cvt 32 64 false) [i],7] = i%8 := by
    change ((i%B%2^32) &&& 2^3-1) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hi]
    omega
  simp only [bitIn,m]
  simp only [IntOp.extend,AluOp.apply,Bool.false_eq_true,ite_false,
    Nat.mod_eq_of_lt (show x < 2^32 by omega),Nat.mod_eq_of_lt (show i%8 < 2^32 by omega),
    Nat.min_eq_left (show i%8 ≤ 32 by omega),Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
  omega

def appendBit (x y q : ℕ) :=
  let a := scaled x 1
  let b := IntOp.either (IntOp.ltU 64 a x) (IntOp.geU 64 a q)
  sumWord (minus a (IntOp.choose q 0 b)) y q

theorem appendBit_eq (hx : x < q) (hy : y < q) (lim : q ≤ B) :
    appendBit x y (q%B) = (2*x+y)%q := by
  have dbl : scaled x 1 = plus x x := by
    rw [scaled_eq (by decide),plus_eq,pow_one,Nat.mul_two]
  rw [appendBit,dbl]
  change sumWord (sumWord x x (q%B)) y (q%B) = _
  rw [sum_eq hx hx lim,sum_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hx)) hy lim,
    Nat.mod_add_mod,two_mul]

end SigabaNeo.Lattices.GPU.Runtime.BitOps
