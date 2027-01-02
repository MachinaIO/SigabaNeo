import SigabaNeoStd.GPU.PTX.Block.Integer

/-! # Word arithmetic at a change of integer width -/

namespace PtxSym.Block.Scalar.IntOp
open Lachesis

def quot (w x y : ℕ) := AluOp.apply (.div w false) [x,y]

def rest (w x y : ℕ) :=
  AluOp.apply (.sub w) [x, AluOp.apply (.mulLo w) [quot w x y,y]]

def highWord (x : ℕ) := (x &&& 18446744069414584320)%2^64

def lowMask (x k : ℕ) :=
  let z := AluOp.apply (.shl 64) [18446744073709551615,k]
  AluOp.apply (.and 64) [x, AluOp.apply (.not 64) [z]]

def signedRight (x k : ℕ) := AluOp.apply (.shr 64 true) [x,k]

def addSign (p x : ℕ) :=
  let v := AluOp.apply (.cvt 32 64 false) [x]
  let z := AluOp.apply (.shr 32 true) [v,31]
  AluOp.apply (.add 32) [AluOp.apply (.and 32) [z,p],v]

/-- The CUDA signed correction is a single addition. This definition
also specifies the behavior on a noncanonical signed word. -/
def corrected (p x : ℕ) :=
  let v := x%2^32
  if v < 2^31 then v else (p+v)%2^32

variable {w x y p k : ℕ}

theorem quot_eq (hx : x < 2^w) (hy : y < 2^w) : quot w x y = x/y := by
  simp only [quot,AluOp.apply,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem rest_eq (hx : x < 2^w) (hy : y < 2^w) : rest w x y = x%y := by
  have le := Nat.div_mul_le_self x y
  simp only [rest,quot_eq hx hy,AluOp.apply,Nat.mod_eq_of_lt (le.trans_lt hx)]
  rw [← Int.natCast_sub le,asNat,← Nat.mod_eq_sub_div_mul,Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt hx)]

theorem highWord_eq (hx : x < 2^64) : highWord x = 0 ↔ x < 2^32 := by
  have h := high_eq hx (by decide : 0 < 2^64)
  simp only [high,Nat.or_zero,Nat.mod_eq_of_lt hx] at h
  exact h.trans (and_iff_left (by decide))

theorem highWord_test (hx : x < 2^64) :
    taken (bit (Cmp.eq.on 64 true (highWord x) 0)) = decide (x < 2^32) := by
  rw [taken_bit,Bool.eq_iff_iff,signed64 (by unfold highWord; exact Nat.mod_lt _ (by decide))
    (by decide),decide_eq_true_eq,highWord_eq hx]

theorem signedRight_eq (x : ℕ) (hk : k ≤ 64) :
    signedRight x k = ofInt 64 (toInt 64 x/2^k) := by
  simp only [signedRight,AluOp.apply,ite_true,Nat.mod_eq_of_lt (show k < 2^32 by omega)]
  rw [show Nat.min k 64 = k from min_eq_left hk]

theorem lowMask_eq (x : ℕ) (hk : k ≤ 64) : lowMask x k = x%2^k := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have nz : 0 < (2:ℕ)^k := by positivity
  have shift : ((2^64-1)*2^k)%2^64 = 2^64-2^k := by
    rw [show (2^64-1)*2^k = 2^64*(2^k-1)+(2^64-2^k) by
      rw [Nat.sub_mul,Nat.mul_sub]; omega, Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  simp only [lowMask,AluOp.apply,Nat.mod_eq_of_lt (show k < 2^32 by omega),
    show Nat.min k 64 = k from min_eq_left hk,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show 2^64-2^k < 2^64 by omega),
    show (18446744073709551615:ℕ) = 2^64-1 by decide,shift,
    show 2^64-1-(2^64-2^k)=2^k-1 by omega,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt ((Nat.mod_lt x nz).trans_le le)]

theorem addSign_eq (hp : p < 2^32) (x : ℕ) : addSign p x = corrected p x := by
  let v := x%2^32
  have hv : v < 2^32 := Nat.mod_lt _ (by decide)
  have cvt : AluOp.apply (.cvt 32 64 false) [x] = v :=
    Nat.mod_mod_of_dvd x (pow_dvd_pow _ (by decide : 32 ≤ 64))
  have sign : AluOp.apply (.shr 32 true) [v,31] = if v < 2^31 then 0 else 2^32-1 := by
    change ofInt 32 (toInt 32 v/2^31) = _
    simp only [toInt,Nat.mod_eq_of_lt hv,show 32-1=31 by decide]
    split <;> unfold ofInt <;> omega
  simp only [addSign,cvt,sign,corrected]
  by_cases small : v < 2^31
  · simp only [small,ite_true,AluOp.apply,Nat.zero_and,Nat.zero_mod,Nat.zero_add,
      Nat.mod_eq_of_lt hv]
    exact (ite_eq_left small).symm
  · simp only [small,ite_false,AluOp.apply]
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hp]
    exact (ite_eq_right small).symm

end PtxSym.Block.Scalar.IntOp
