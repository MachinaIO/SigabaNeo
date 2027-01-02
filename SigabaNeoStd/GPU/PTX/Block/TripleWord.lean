import SigabaNeoStd.GPU.PTX.Block.DoubleWordSum
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Unsigned products and comparisons on two and three 64-bit limbs -/

namespace PtxSym.Block.Scalar.TripleWord
open Lachesis DoubleWord
open IntOp (choose bit ltU geU extend)

set_option maxHeartbeats 2100000
set_option maxRecDepth 16384

abbrev size : ℕ := 2^128
abbrev modulus : ℕ := 2^192
abbrev Triple := Pair × ℕ

def split (x : ℕ) : Triple := (limbs (x%size),x/size)
def small (x : Pair) : Triple := (x,0)
def times (x : Pair) (w : ℕ) : Triple :=
  let m := addWord (high x.1 w) (mul x.2 w)
  ((low x.1 w,m.1),m.2)

def same (x y : ℕ) := AluOp.apply (.setp .eq 64 true) [x,y]
def nonzero (x : ℕ) := AluOp.apply (.setp .ne 64 true) [x,0]
def flags (u v eq : ℕ) :=
  choose (choose (2^32-1) 0 u) (choose (2^32-1) 0 v) eq

def less (x y : Pair) := flags (ltU 64 x.1 y.1) (ltU 64 x.2 y.2) (same x.2 y.2)
def atLeast (x y : Pair) := flags (geU 64 x.1 y.1) (geU 64 x.2 y.2) (same x.2 y.2)
def selectBit (v : ℕ) := AluOp.apply (.and 64) [extend v,1]
def flag (v : ℕ) := AluOp.apply (.setp .eq 32 false) [(v &&& 1)%2^32,1]
def dec (v : ℕ) := choose (base-1) 0 (flag v)

variable {a b x y w : ℕ}

theorem product_lt (hx : x < size) (hw : w < base) : x*w < modulus :=
  show x*w < size*base from Nat.mul_lt_mul_of_lt_of_lt hx hw

theorem small_eq (hx : x < size) : small (limbs x) = split x := by
  rw [split,Nat.mod_eq_of_lt hx,Nat.div_eq_of_lt hx];rfl

theorem times_eq (hx : x < size) (hw : w < base) :
    times (limbs x) w = split (x*w) := by
  have l := lo_lt x
  have h := hi_lt hx
  have lp := prod_lt l hw
  have hp := prod_lt h hw
  have eq : x*w = base*((limbs x).2*w)+(limbs x).1*w := by
    rw [Nat.mul_comm base ((limbs x).2*w),Nat.mul_right_comm,← Nat.add_mul,
      Nat.mul_comm _ base]
    exact congrArg (· * w) (Nat.div_add_mod x base).symm
  have b := product_lt hx hw
  have fit : (limbs x).2*w + (limbs x).1*w / base < base*base := by
    unfold modulus base at *
    omega
  rw [times,high_eq l hw,mul_eq h hw,addWord_eq (show (limbs x).1*w / base < base from hi_lt lp) hp fit,low_eq]
  apply Prod.ext
  · apply Prod.ext
    all_goals
      dsimp only [split,limbs,size,base] at *
      omega
  · dsimp only [split,limbs,size,base] at *
    omega

theorem same_eq (hx : x < base) (hy : y < base) : same x y = bit (decide (x = y)) := by
  change bit (Cmp.eq.on 64 true x y) = _
  exact congrArg bit (Bool.eq_iff_iff.mpr ((IntOp.signed64 hx hy).trans decide_eq_true_iff.symm))

theorem nonzero_eq (hx : x < base) : nonzero x = bit (decide (x ≠ 0)) := by
  change bit (!(Cmp.eq.on 64 true x 0)) = _
  rw [show Cmp.eq.on 64 true x 0 = decide (x = 0) from
    Bool.eq_iff_iff.mpr ((IntOp.signed64 hx (by decide)).trans decide_eq_true_iff.symm),decide_not]

private theorem flags_eq (a b e : Bool) :
    flags (bit a) (bit b) (bit e) = if (if e then a else b) then 2^32-1 else 0 := by
  cases a <;> cases b <;> cases e <;> rfl

theorem less_eq (hx : x < size) (hy : y < size) :
    less (limbs x) (limbs y) = if x < y then 2^32-1 else 0 := by
  rw [less,IntOp.ltU_eq (lo_lt _) (lo_lt _),IntOp.ltU_eq (hi_lt hx) (hi_lt hy),
    same_eq (hi_lt hx) (hi_lt hy),flags_eq]
  have choose : (if decide ((limbs x).2 = (limbs y).2) then
      decide ((limbs x).1 < (limbs y).1) else decide ((limbs x).2 < (limbs y).2)) =
      decide (x < y) := by
    apply Bool.eq_iff_iff.mpr
    split
    next h =>
      rw [decide_eq_true_iff,decide_eq_true_iff]
      have eq := of_decide_eq_true h
      simp only [limbs,base] at eq ⊢
      omega
    next h =>
      rw [decide_eq_true_iff,decide_eq_true_iff]
      have ne := mt decide_eq_true h
      simp only [limbs,base] at ne ⊢
      omega
  rw [choose]
  simp

theorem atLeast_eq (hx : x < size) (hy : y < size) :
    atLeast (limbs x) (limbs y) = if y ≤ x then 2^32-1 else 0 := by
  rw [atLeast,IntOp.geU_eq (lo_lt _) (lo_lt _),IntOp.geU_eq (hi_lt hx) (hi_lt hy),
    same_eq (hi_lt hx) (hi_lt hy),flags_eq]
  have choose : (if decide ((limbs x).2 = (limbs y).2) then
      decide ((limbs y).1 ≤ (limbs x).1) else decide ((limbs y).2 ≤ (limbs x).2)) =
      decide (y ≤ x) := by
    apply Bool.eq_iff_iff.mpr
    split
    next h =>
      rw [decide_eq_true_iff,decide_eq_true_iff]
      have eq := of_decide_eq_true h
      simp only [limbs,base] at eq ⊢
      omega
    next h =>
      rw [decide_eq_true_iff,decide_eq_true_iff]
      have ne := mt decide_eq_true h
      simp only [limbs,base] at ne ⊢
      omega
  rw [choose]
  simp

theorem flag_lt (hx : x < size) (hy : y < size) :
    flag (less (limbs x) (limbs y)) = bit (decide (x < y)) := by
  rw [less_eq hx hy]
  split <;> simp only [*,decide_true,decide_false] <;> rfl

theorem flag_ge (hx : x < size) (hy : y < size) :
    flag (atLeast (limbs x) (limbs y)) = bit (decide (y ≤ x)) := by
  rw [atLeast_eq hx hy]
  split <;> simp only [*,decide_true,decide_false] <;> rfl

theorem selectBit_lt (hx : x < size) (hy : y < size) :
    selectBit (less (limbs x) (limbs y)) = if x < y then 1 else 0 := by
  rw [less_eq hx hy];split <;> rfl

end PtxSym.Block.Scalar.TripleWord
