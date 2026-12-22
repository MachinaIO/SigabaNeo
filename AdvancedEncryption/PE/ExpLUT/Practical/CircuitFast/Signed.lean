import PE.ExpLUT.Practical.CircuitFast.Guard
import Std.Tactic.BVDecide.Bitblast.BVExpr

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
/-- A sign bit broadcast as a mask. -/
def mask (k : ℕ) (x : BVExpr w) : BVExpr k :=
  .replicate k (.extract (w-1) 1 x) (by simp)

variable (σ : BVExpr.Assignment)
theorem transport {a b : ℕ} (h : a=b) (y : BitVec b) : (h ▸ y : BitVec a) = y.cast h.symm := by
  subst b
  rfl

theorem mask_ok (k : ℕ) (x : BVExpr w) :
    (mask k x).eval σ = if (x.eval σ).msb then BitVec.allOnes k else 0#k := by
  unfold mask
  rw [BVExpr.eval,BVExpr.eval,transport (by simp : k = 1*k)]
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_cast,BitVec.getLsbD_replicate]
  simp [hi,Nat.mod_one]
  split <;> rename_i h <;> rw [BitVec.msb_eq_getLsbD_last] at h <;> simp_all

def mux (x a b : BVExpr w) : BVExpr w :=
  let z := mask w x
  .bin (.bin a .and z) .or (.bin b .and (.un .not z))

theorem mux_ok (x a b : BVExpr w) : (mux x a b).eval σ =
    if (x.eval σ).msb then a.eval σ else b.eval σ := by
  simp only [mux,BVExpr.eval,mask_ok,BVBinOp.eval,BVUnOp.eval]
  cases (x.eval σ).msb <;> simp

def extend (x : BVExpr w) (h : w ≤ n) : BVExpr n :=
  .append (mask (n-w) x) x (by omega)

theorem extend_ok (x : BVExpr w) (h : w ≤ n) :
    ((extend x h).eval σ).toInt = (x.eval σ).toInt := by
  have e : (extend x h).eval σ = (x.eval σ).signExtend n := by
    rw [BitVec.signExtend_eq_append_of_le h,extend,BVExpr.eval,mask_ok,transport (by omega : n = n-w+w)]
  rw [e,BitVec.toInt_signExtend_of_le h]

def neg (x : BVExpr w) : BVExpr w := .bin (.un .not x) .add (.const 1#w)
theorem neg_ok (x : BVExpr w) : (neg x).eval σ = -(x.eval σ) :=
  (BitVec.neg_eq_not_add _).symm

def sub (x y : BVExpr w) : BVExpr w := .bin x .add (neg y)
theorem sub_ok (x y : BVExpr w) : (sub x y).eval σ = x.eval σ - y.eval σ := by
  rw [sub,BVExpr.eval,neg_ok,BVBinOp.eval,BitVec.sub_eq_add_neg]

def sdiv (x y : BVExpr w) : BVExpr w :=
  let a := mux x (neg x) x
  let b := mux y (neg y) y
  let z := BVExpr.bin a .udiv b
  mux (.bin x .xor y) (neg z) z

theorem sdiv_ok (x y : BVExpr w) : (sdiv x y).eval σ = (x.eval σ).sdiv (y.eval σ) := by
  unfold sdiv
  rw [mux_ok,neg_ok,BitVec.sdiv_eq]
  simp only [BVExpr.eval,BVBinOp.eval,BitVec.msb_xor,mux_ok,neg_ok]
  cases (x.eval σ).msb <;> cases (y.eval σ).msb <;> rfl

end
end ExpLUTSaved.KeyNet.Fast.Emit
