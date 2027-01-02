import SigabaNeoStd.GPU.PTX.Block.Integer

/-! # Two-register unsigned arithmetic

The decoder represents a carry by a 128-bit comparison before truncation.
The second subtraction uses one minus the no-borrow predicate. -/

namespace PtxSym.Block.Scalar.DoubleWord

open Lachesis IntOp

set_option maxHeartbeats 900000

abbrev base : ℕ := 2^64
abbrev Pair := ℕ × ℕ

def limbs (x : ℕ) : Pair := (x%base,x/base)
def up (x : ℕ) := AluOp.apply (.cvt 128 64 false) [x]
def down (x : ℕ) := AluOp.apply (.cvt 64 128 false) [x]
def low (x y : ℕ) := AluOp.apply (.mulLo 64) [x,y]
def high (x y : ℕ) := AluOp.apply (.mulHi 64 false) [x,y]
def plus (x y : ℕ) := AluOp.apply (.add 64) [x,y]
def minus (x y : ℕ) := AluOp.apply (.sub 64) [x,y]
def add (x y : ℕ) := AluOp.apply (.add 128) [x,y]
def sub (x y : ℕ) := AluOp.apply (.sub 128) [x,y]
def carry (x y : ℕ) := AluOp.apply (.setp .ge 128 false) [x,y]

def mul (x y : ℕ) : Pair := (low x y,high x y)
def square (x : ℕ) : Pair :=
  let z := low x 0
  (low x x,plus (plus (high x x) z) z)

def addWord (x : ℕ) (y : Pair) : Pair :=
  let lo := add (up x) (up y.1)
  let hi := add (up y.2) (add (up 0) (carry lo base))
  (down lo,down hi)

def timesWord (x : Pair) (y : ℕ) : Pair :=
  (low x.1 y,plus (high x.1 y) (low x.2 y))

def diff (x y : Pair) : Pair :=
  let lo := sub (up x.1) (up y.1)
  let flag := carry (up x.1) (up y.1)
  let hi := sub (up x.2) (add (up y.2) (sub 1 flag))
  (down lo,down hi)

variable {x y : ℕ}

theorem lo_lt (x : ℕ) : (limbs x).1 < base := Nat.mod_lt _ (by decide)

theorem hi_lt (hx : x < base*base) : (limbs x).2 < base :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < base)).mpr hx

theorem prod_lt (hx : x < base) (hy : y < base) : x*y < base*base :=
  Nat.mul_lt_mul_of_lt_of_lt hx hy

theorem up_eq (h : x < base) : up x = x := by
  change x%base%2^128 = x
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (h.trans (by decide))]

theorem down_eq (x : ℕ) : down x = x%base :=
  Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (by decide : 64 ≤ 128))

theorem low_eq (x y : ℕ) : low x y = x*y%base := rfl

theorem high_eq (hx : x < base) (hy : y < base) : high x y = x*y/base := by
  simp only [high,AluOp.apply,product,Bool.false_eq_true,ite_false,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  change ofInt 64 (↑(x*y:ℕ) / (↑base:ℤ)) = x*y/base
  rw [← Int.natCast_ediv,asNat,Nat.mod_eq_of_lt (show x*y/base < base from hi_lt (prod_lt hx hy))]

theorem plus_eq (x y : ℕ) : plus x y = (x+y)%base := rfl

theorem minus_eq (x y : ℕ) (h : y ≤ x+base) : minus x y = (x+base-y)%base := by
  rw [← asNat,Int.natCast_sub h,Int.natCast_add,add_sub_right_comm]
  change ofInt 64 ((x:ℤ)-y) = ofInt 64 (((x:ℤ)-y)+↑base)
  rw [ofInt,ofInt,show (↑base:ℤ) = 2^64 by norm_num [base],Int.add_emod_right]

theorem add_eq (h : x+y < 2^128) : add x y = x+y := Nat.mod_eq_of_lt h

theorem sub_eq (h : y ≤ x) (hx : x < 2^128) : sub x y = x-y := by
  change ofInt 128 ((x:ℤ)-y) = _
  rw [← Int.natCast_sub h,asNat,Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt hx)]

theorem down_sub (x y : ℕ) (h : y ≤ x+base) : down (sub x y) = (x+base-y)%base := by
  rw [← minus_eq x y h,down_eq]
  change ofInt 128 ((x:ℤ)-y)%base = ofInt 64 ((x:ℤ)-y)
  let v := (x:ℤ)-y
  have pos : 0 ≤ v%2^128 := Int.emod_nonneg _ (by decide)
  rw [← asNat]
  unfold ofInt
  rw [Int.toNat_of_nonneg pos]
  rw [Int.emod_emod_of_dvd _ (pow_dvd_pow (2:ℤ) (by decide : 64 ≤ 128))]

theorem carry_eq (hx : x < 2^128) (hy : y < 2^128) :
    carry x y = if y ≤ x then 1 else 0 := by
  simp only [carry,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_le,decide_eq_true_eq]

theorem mul_eq (hx : x < base) (hy : y < base) : mul x y = limbs (x*y) :=
  Prod.ext rfl (high_eq hx hy)

theorem square_eq (hx : x < base) : square x = limbs (x*x) := by
  have hi : x*x/base < base := hi_lt (prod_lt hx hx)
  simp only [square,high_eq hx hx,low_eq,plus_eq,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,
    Nat.mod_eq_of_lt hi]
  rfl

theorem timesWord_eq (hy : y < base) (hxy : x*y < base*base) :
    timesWord (limbs x) y = limbs (x*y) := by
  have pair := high_eq (show x%base < base from lo_lt x) hy
  have eq : x*y = x%base*y + base*(x/base*y) := by
    rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
  have quo : x*y/base = x%base*y/base+x/base*y := by
    conv => lhs; rw [eq,Nat.add_mul_div_left _ _ (by decide)]
  have le : x*y/base < base := hi_lt hxy
  refine Prod.ext ?_ ?_
  · change (x%base*y)%base = x*y%base
    exact Nat.mod_mul_mod _ _ _
  · simp only [timesWord,plus_eq,pair,low_eq,limbs]
    rw [Nat.add_mod_mod,← quo,Nat.mod_eq_of_lt le]

theorem addWord_eq (hx : x < base) (hy : y < base*base) (h : y+x < base*base) :
    addWord x (limbs y) = limbs (y+x) := by
  have l := lo_lt y
  have u := hi_lt hy
  have lowBound : x+(limbs y).1 < 2^128 := by unfold base at *; omega
  rw [addWord,up_eq hx,up_eq l,up_eq u,up_eq (by decide : 0 < base),
    add_eq lowBound,carry_eq lowBound (by decide),down_eq,down_eq]
  unfold limbs base at *
  split <;> rw [add_eq (x:=0) (by omega),add_eq (by omega)] <;> exact Prod.ext (by dsimp [base]; omega) (by dsimp [base]; omega)

theorem diff_wrap (hx : x < base*base) (hy : y < base*base) :
    diff (limbs x) (limbs y) = limbs ((x+base*base-y)%(base*base)) := by
  have lx := lo_lt x
  have ly := lo_lt y
  have ux := hi_lt hx
  have uy := hi_lt hy
  rw [diff,up_eq lx,up_eq ly,up_eq ux,up_eq uy,carry_eq (lx.trans (by decide)) (ly.trans (by decide)),
    down_sub _ _ (ly.le.trans (Nat.le_add_left ..))]
  unfold limbs base at *
  split
  · rw [sub_eq (by decide : 1 ≤ 1) (by decide),add_eq (by omega),down_sub _ _ (by unfold base; omega)]
    exact Prod.ext (by dsimp [base]; omega) (by dsimp [base]; omega)
  · rw [sub_eq (by decide : 0 ≤ 1) (by decide),add_eq (by omega),down_sub _ _ (by unfold base; omega)]
    exact Prod.ext (by dsimp [base]; omega) (by dsimp [base]; omega)

theorem diff_eq (hx : x < base*base) (le : y ≤ x) :
    diff (limbs x) (limbs y) = limbs (x-y) := by
  rw [diff_wrap hx (le.trans_lt hx)]
  congr 1
  unfold base at *
  omega

end PtxSym.Block.Scalar.DoubleWord
