import SigabaNeoStd.Lattices.GPU.Runtime.GaussianDivide
import SigabaNeoStd.GPU.PTX.Block.Fields

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
variable {q : Ratio} {cap : ℕ}

def Ratio.Valid (q : Ratio) (v : Input) := q.whole < D ∧ q.rem < v.denom

theorem ratioBound (h : Valid v) (hx : x < B) :
    (Ratio.quotient (v.square x) v.denom).Valid v :=
  ⟨(Nat.div_le_self ..).trans_lt (squarePair_eq h hx).2,Nat.mod_lt _ h.denom.1⟩

theorem doubleBound (h : Valid v) (u : q.Valid v) (l : q.whole < B) :
    (q.twice v.denom).Valid v := by
  have := u.2
  have := h.denom.2
  unfold Ratio.Valid Ratio.twice
  have small := bool_lt (decide (v.denom ≤ 2*q.rem))
  simp only [decide_eq_true_eq]
  split <;> omega

theorem capBound (h : Valid v) (ok : c.Valid v.words) (l : k ≤ 2^63) :
    v.budget c+k+1 < B := by have := h.budget ok;omega

def wholeStep (u : Pair) (b : ℕ) : Pair :=
  (AluOp.apply (.bfi 64) [u.1,b,1,63],join (scaled u.2 1) (shr u.1 63))

theorem wholeStep_eq (l : x < B) (b : Bool) :
    wholeStep (limbs x) b.toNat = limbs (2*x+b.toNat) := by
  have small : b.toNat < 2 := by cases b <;> decide
  have e : AluOp.apply (.bfi 64) [x,b.toNat,1,63] = (2*x+b.toNat)%B := by
    change ofBits 64 (fun i => if 1 ≤ i ∧ i < 1+63 then x.testBit (i-1) else b.toNat.testBit i) = _
    rw [restoreBits _ (joinBits 1 x b.toNat) 64 fun i hi => by
      rw [joinBits_test]
      by_cases lt : i < 1
      · rw [ite_eq_left lt,ite_eq_right (by omega)]
      · rw [ite_eq_right lt,ite_eq_left (by omega)]]
    rw [joinBits,pow_one,Nat.mod_eq_of_lt small]
  have bit : x/2^63 < 2^1 := by omega
  simp only [wholeStep,limbs,base,Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l,e,
    shr_eq l (by decide : 63 ≤ 64),join_eq _ bit (by decide),
    Prod.mk.injEq]
  refine ⟨trivial,?_⟩
  rw [mul_zero,zero_add,Nat.mod_eq_of_lt (show x/2^63 < B by omega)]
  exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm

def remStep (u p : Pair) :=
  let test := asPred (pairTest .lt u p)
  diff u (IntOp.choose 0 p.1 test, IntOp.choose 0 p.2 test)

theorem remStep_eq (hx : x < D) (hy : y < D) :
    remStep (limbs x) (limbs y) = limbs (if decide (y ≤ x) then x-y else x) := by
  rw [remStep,pair_lt hx hy,pred_mask,choose_eq,choose_eq]
  simp only [decide_eq_true_eq]
  by_cases e : x < y
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_right (Nat.not_le.mpr e)]
    exact DoubleWord.diff_eq (y:=0) hx (Nat.zero_le _)
  · rw [ite_eq_right e,ite_eq_right e,ite_eq_left (Nat.le_of_not_lt e)]
    exact DoubleWord.diff_eq hx (Nat.le_of_not_lt e)

theorem twice_eq (h : Valid v) (u : q.Valid v) (l : q.whole < B) :
    let r := dbl (limbs q.rem)
    let d := limbs v.denom
    wholeStep (limbs q.whole) (asWord (pairTest .ge r d)) =
      limbs (q.twice v.denom).whole ∧ remStep r d = limbs (q.twice v.denom).rem := by
  have s := u.2.trans_le h.denom.2
  have m : 2*q.rem < D := by omega
  have d := h.denom.2.trans_lt (by decide : 2^127 < D)
  dsimp only
  rw [dbl_eq s,pair_ge m d,word_mask,wholeStep_eq l,remStep_eq m d]
  exact ⟨rfl,rfl⟩

theorem cap_eq (h : Valid v) (ok : c.Valid v.words) (l : k ≤ 2^63) :
    Wide.bump (Wide.bump (scaled (c.left v.words) 6,shr (c.left v.words) 58) k)
      (ext c.avail) = limbs (v.budget c+k) := by
  have bound := capBound h ok l
  have := ok.avail
  have small : 64*c.left v.words+k < B := by
    unfold Input.budget Cursor.remaining at bound;omega
  have pair : (scaled (c.left v.words) 6,shr (c.left v.words) 58) =
      limbs (64*c.left v.words) := by
    rw [scaled_eq (by decide),shr_eq (left_lt h c) (by decide)]
    simp only [limbs,base,Prod.mk.injEq]
    omega
  rw [pair,ext_eq (by omega),Wide.bump_eq,Wide.bump_eq,
    addWord_eq (by unfold base;omega) (by unfold base;omega) (by unfold base;omega),
    addWord_eq (by unfold base;omega) (by unfold base;omega) (by unfold base;omega)]
  congr 1;unfold Input.budget Cursor.remaining;omega

def twice32 (n : ℕ) := AluOp.apply (.shl 32) [n,1]
theorem twice32_eq (h : Valid v) : twice32 v.precision = 2*v.precision := by
  change (v.precision <<< 1)%2^32 = _
  rw [Nat.shiftLeft_eq,pow_one,mul_comm,Nat.mod_eq_of_lt h.precision]

theorem again32 (b : x < 2^32) :
    AluOp.apply (.setp .ne 32 true) [x,0] = bit (decide (x ≠ 0)) := by
  have e : Cmp.ne.on 32 true x 0 = decide (x ≠ 0) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,ne_eq,← not_congr (IntOp.signed32 b (by decide))]
    simp [Cmp.on,Cmp.test]
  exact congrArg bit e

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
