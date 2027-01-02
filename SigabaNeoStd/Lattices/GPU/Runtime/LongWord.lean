import SigabaNeoStd.Lattices.GPU.Runtime.MixedWide
import SigabaNeoStd.Lattices.GPU.Runtime.WideQuotient
import SigabaNeoStd.Lattices.GPU.Runtime.Digits

namespace SigabaNeo.Lattices.GPU.Runtime.LongWord
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {x y a b c m n p k j : ℕ}

/-! Little-endian multiplication by one limb with an optional addend and
initial carry. The identity for the unprocessed suffix also covers a
radix equal to 2^64, which is represented by zero on the device. -/

abbrev part (x j : ℕ) := Digits.digit B x j

theorem fits (x j : ℕ) : part x j < B := Nat.mod_lt _ (by decide)

theorem splitAt (x j : ℕ) : x/B^j = part x j+B*(x/B^(j+1)) := by
  rw [part,Digits.digit,pow_succ B j,← Nat.div_div_eq_div_mul,add_comm,Nat.div_add_mod]

def transfer (m x a c : ℕ) : ℕ → ℕ
  | 0 => c
  | j+1 => (m*part x j+part a j+transfer m x a c j)/B

theorem transfer_lt (hm : m < B) (hc : c < B) (x a j : ℕ) : transfer m x a c j < B := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    rw [transfer,Nat.div_lt_iff_lt_mul (by decide : 0 < B)]
    have := Nat.mul_le_mul (show m ≤ B-1 by omega) (show part x j ≤ B-1 from Nat.le_sub_one_of_lt (fits ..))
    have := fits a j
    omega

theorem suffix (m x a c j : ℕ) :
    (m*x+a+c)/B^j = m*(x/B^j)+a/B^j+transfer m x a c j := by
  induction j with
  | zero => simp [transfer]
  | succ j ih =>
    rw [pow_succ B j,← Nat.div_div_eq_div_mul,ih,splitAt x j,splitAt a j,transfer,
      show m*(part x j+B*(x/B^(j+1)))+(part a j+B*(a/B^(j+1)))+transfer m x a c j =
        m*part x j+part a j+transfer m x a c j+B*(m*(x/B^(j+1))+a/B^(j+1)) by ring,
      Nat.add_mul_div_left _ _ (by decide),pow_succ B j,add_comm]

theorem column (m x a c j : ℕ) :
    (m*part x j+part a j+transfer m x a c j)%B = part (m*x+a+c) j := by
  unfold part Digits.digit
  rw [suffix,Nat.add_mod _ (transfer ..),Nat.add_mod _ (transfer ..),Nat.add_mod _ (a/B^j),
    Nat.add_mod _ (a/B^j%B),Nat.mod_mod,Nat.mul_mod m (x/B^j),Nat.mul_mod m (x/B^j%B),Nat.mod_mod]

theorem overflow (lt : x < B^n) (la : a < B^n) (m c : ℕ) :
    transfer m x a c n = (m*x+a+c)/B^n := by
  rw [suffix,Nat.div_eq_of_lt lt,Nat.div_eq_of_lt la,mul_zero,add_zero,zero_add]

theorem simple_lt (hm : m ≤ B) (hc : c < B) (x j : ℕ) : transfer m x 0 c j < B := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    rw [transfer,show part 0 j = 0 by simp [part,Digits.digit],add_zero,
      Nat.div_lt_iff_lt_mul (by decide : 0 < B)]
    exact Mixed.fits hm (fits ..) ih

theorem simple (pos : 0 < m) (hm : m ≤ B) (hc : c < B) (x j : ℕ) :
    Mixed.mac (m%B) (part x j) (transfer m x 0 c j) =
      (part (m*x+c) j,transfer m x 0 c (j+1)) := by
  have e := column m x 0 c j
  rw [show part 0 j = 0 by simp [part,Digits.digit],add_zero,add_zero] at e
  rw [Mixed.mac_eq pos hm (fits ..) (simple_lt hm hc ..),limbs,base,e,transfer,
    show part 0 j = 0 by simp [part,Digits.digit],add_zero]

theorem full (hm : m < B) (x a j : ℕ) :
    sum (Wide.bump (part a j,0) (transfer m x a 0 j)) (DoubleWord.mul (part x j) m) =
      (part (m*x+a) j,transfer m x a 0 (j+1)) := by
  rw [Mixed.product_plus (fits ..) hm (fits ..) (transfer_lt hm (by decide) ..),
    mul_comm (part x j),limbs,base,column,add_zero,transfer]

end SigabaNeo.Lattices.GPU.Runtime.LongWord
