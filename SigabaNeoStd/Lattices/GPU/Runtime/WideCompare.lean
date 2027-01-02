import SigabaNeoStd.Lattices.GPU.Runtime.Correction
import SigabaNeoStd.Lattices.GPU.Runtime.BitOps
import SigabaNeoStd.GPU.PTX.Block.Leading

namespace SigabaNeo.Lattices.GPU.Runtime.BitOps
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)
variable {x y : ℕ}

/-! Double-word comparisons for the sampler and CRT conversions. PTX emits
a 32-bit all-ones mask, then observes its least significant bit. -/
open IntOp
def mbit (b : Bool) := IntOp.choose 4294967295 0 (bit b)
def asPred (x : ℕ) :=
  AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [x,1],1]
def asWord (x : ℕ) := mask (IntOp.extend x) 1
def asShort (x : ℕ) :=
  AluOp.apply (.and 16) [AluOp.apply (.cvt 16 32 false) [x],1]

theorem pred_mask (b : Bool) : asPred (mbit b) = bit b := by cases b <;> rfl
theorem word_mask (b : Bool) : asWord (mbit b) = b.toNat := by cases b <;> rfl
theorem short_mask (b : Bool) : asShort (mbit b) = b.toNat := by cases b <;> rfl

def pairTest (op : Cmp) (u v : Pair) :=
  let cmp := fun (x y : ℕ) => IntOp.choose 4294967295 0 (AluOp.apply (.setp op 64 false) [x,y])
  IntOp.choose (cmp u.1 v.1) (cmp u.2 v.2) (AluOp.apply (.setp .eq 64 true) [u.2,v.2])

private theorem compareMask {h a b c : Bool} (same : h = true → a = c)
    (ne : ¬h = true → b = c) :
    (if h then mbit a else mbit b) = mbit c := by
  split
  · rw [same ‹_›]
  · rw [ne ‹_›]

theorem pair_ge (hx : x < D) (hy : y < D) :
    pairTest .ge (limbs x) (limbs y) = mbit (decide (y ≤ x)) := by
  rw [pairTest,eq64 (hi_lt hx) (hi_lt hy)]
  change IntOp.choose (IntOp.choose 4294967295 0 (geU 64 (limbs x).1 (limbs y).1))
    (IntOp.choose 4294967295 0 (geU 64 (limbs x).2 (limbs y).2))
    (bit (decide ((limbs x).2=(limbs y).2))) = _
  rw [geU_eq (lo_lt x) (lo_lt y),geU_eq (hi_lt hx) (hi_lt hy),choose_eq]
  apply compareMask <;> intro h <;> rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] <;>
    rw [decide_eq_true_eq] at h <;> simp only [limbs,base] at h ⊢ <;> omega

theorem pair_gt (hx : x < D) (hy : y < D) :
    pairTest .gt (limbs x) (limbs y) = mbit (decide (y < x)) := by
  rw [pairTest,eq64 (hi_lt hx) (hi_lt hy)]
  dsimp only
  rw [gtU_eq (lo_lt x) (lo_lt y),gtU_eq (hi_lt hx) (hi_lt hy),choose_eq]
  apply compareMask <;> intro h <;> rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] <;>
    rw [decide_eq_true_eq] at h <;> simp only [limbs,base] at h ⊢ <;> omega

theorem pair_lt (hx : x < D) (hy : y < D) :
    pairTest .lt (limbs x) (limbs y) = mbit (decide (x < y)) := by
  rw [pairTest,eq64 (hi_lt hx) (hi_lt hy)]
  change IntOp.choose (IntOp.choose 4294967295 0 (ltU 64 (limbs x).1 (limbs y).1))
    (IntOp.choose 4294967295 0 (ltU 64 (limbs x).2 (limbs y).2))
    (bit (decide ((limbs x).2=(limbs y).2))) = _
  rw [ltU_eq (lo_lt x) (lo_lt y),ltU_eq (hi_lt hx) (hi_lt hy),choose_eq]
  apply compareMask <;> intro h <;> rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] <;>
    rw [decide_eq_true_eq] at h <;> simp only [limbs,base] at h ⊢ <;> omega

theorem pair_le (hx : x < D) (hy : y < D) :
    pairTest .le (limbs x) (limbs y) = mbit (decide (x ≤ y)) := by
  rw [pairTest,eq64 (hi_lt hx) (hi_lt hy)]
  dsimp only
  rw [leWord (lo_lt x) (lo_lt y),leWord (hi_lt hx) (hi_lt hy),choose_eq]
  apply compareMask <;> intro h <;> rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] <;>
    rw [decide_eq_true_eq] at h <;> simp only [limbs,base] at h ⊢ <;> omega

end SigabaNeo.Lattices.GPU.Runtime.BitOps
