import SigabaNeoStd.GPU.PTX.Block.TripleWord

/-! # Carry and borrow across a 128-bit low part and a 64-bit high part -/

namespace PtxSym.Block.Scalar.TripleWord
open Lachesis DoubleWord
open IntOp (choose bit)

set_option maxHeartbeats 2100000

def addLow (x : Triple) (y : Pair) : Triple :=
  let z := sum x.1 y
  (z,plus (selectBit (less z x.1)) x.2)

def subLow (x : Triple) (y : Pair) : Triple :=
  (diff x.1 y,minus x.2 (selectBit (less x.1 y)))

def neg (x : Triple) : Triple :=
  let flag := nonzero ((x.1.1 ||| x.1.2)%base)
  (diff (0,0) x.1,minus (choose (base-1) 0 flag) x.2)

def subtract (x y : Triple) : Triple :=
  (diff x.1 y.1,plus (minus x.2 y.2) (dec (less x.1 y.1)))

def signed (p : ℕ) (x : Triple) : Triple :=
  let z := neg x
  ((choose z.1.1 x.1.1 p,choose z.1.2 x.1.2 p),choose z.2 x.2 p)

variable {x y : ℕ}

theorem top_lt (hx : x < modulus) : x/size < base :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < size)).mpr hx

theorem addLow_eq (x : ℕ) (hy : y < size) :
    addLow (split x) (limbs y) = split ((x+y)%modulus) := by
  have a : x%size < size := Nat.mod_lt _ (by decide)
  have b : (x%size+y)%size < size := Nat.mod_lt _ (by decide)
  simp only [addLow,split]
  rw [sum_eq a hy,show base*base = size by decide,selectBit_lt b a,plus_eq]
  unfold size base modulus at *
  apply Prod.ext
  · apply congrArg limbs
    dsimp;omega
  · dsimp
    split <;> omega

theorem subLow_eq (x : ℕ) (hy : y < size) :
    subLow (split x) (limbs y) = split ((x+modulus-y)%modulus) := by
  have a : x%size < size := Nat.mod_lt _ (by decide)
  simp only [subLow,split]
  rw [diff_wrap a hy,selectBit_lt a hy]
  unfold size base modulus at *
  apply Prod.ext
  · apply congrArg limbs
    dsimp;omega
  · dsimp
    split <;> rw [minus_eq _ _ (by unfold base;omega)] <;> unfold base <;> omega

theorem subtract_eq (x : ℕ) (hy : y < modulus) :
    subtract (split x) (split y) = split ((x+modulus-y)%modulus) := by
  have a : x%size < size := Nat.mod_lt _ (by decide)
  have b : y%size < size := Nat.mod_lt _ (by decide)
  have d := top_lt hy
  simp only [subtract,split]
  rw [diff_wrap a b,dec,flag_lt a b,IntOp.choose_eq,
    minus_eq _ _ (d.le.trans (Nat.le_add_left ..)),plus_eq]
  unfold size base modulus at *
  simp only [decide_eq_true_eq]
  apply Prod.ext
  · apply congrArg limbs
    dsimp;omega
  · dsimp
    split <;> omega

theorem nonempty (hx : x < size) :
    nonzero (((limbs x).1 ||| (limbs x).2)%base) = bit (decide (x ≠ 0)) := by
  have a := Nat.or_lt_two_pow (lo_lt x) (hi_lt hx)
  rw [Nat.mod_eq_of_lt a,nonzero_eq a]
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ne_eq,Nat.or_eq_zero_iff,limbs,base]
  omega

theorem neg_eq (hx : x < modulus) : neg (split x) = split ((modulus-x)%modulus) := by
  have a : x%size < size := Nat.mod_lt _ (by decide)
  have d := top_lt hx
  simp only [neg,split]
  rw [show ((0,0) : Pair) = limbs 0 from rfl,diff_wrap (by decide) a,nonempty a,
    IntOp.choose_eq,minus_eq _ _ (by omega)]
  unfold size base modulus at *
  simp only [decide_eq_true_eq]
  apply Prod.ext
  · apply congrArg limbs
    dsimp;omega
  · dsimp
    split <;> omega

theorem signed_eq (hx : x < modulus) (b : Bool) :
    signed (bit b) (split x) = split (if b then (modulus-x)%modulus else x) := by
  rw [signed,neg_eq hx]
  cases b <;> rfl

end PtxSym.Block.Scalar.TripleWord
