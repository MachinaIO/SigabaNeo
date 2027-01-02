import SigabaNeoStd.GPU.PTX.Block.Integer

/-! Branch conditions on signed equality and unsigned order. -/

namespace PtxSym.Block.Scalar.IntOp

open Lachesis

def isZero32 (x : ℕ) := taken (AluOp.apply (.setp .eq 32 true) [x,0])
def nonzero32 (x : ℕ) := taken (AluOp.apply (.setp .ne 32 true) [x,0])

theorem isZero32_eq {x : ℕ} (hx : x < 2^32) : isZero32 x = decide (x=0) := by
  change taken (bit (Cmp.eq.on 32 true x 0)) = _
  rw [taken_bit,Bool.eq_iff_iff,signed32 hx (by decide),decide_eq_true_eq]

theorem nonzero32_eq {x : ℕ} (hx : x < 2^32) : nonzero32 x = decide (x≠0) := by
  have e : Cmp.ne.on 32 true x 0 = !(Cmp.eq.on 32 true x 0) := rfl
  change taken (bit (Cmp.ne.on 32 true x 0)) = _
  rw [taken_bit,e,← taken_bit (Cmp.eq.on 32 true x 0)]
  change (!isZero32 x) = _
  rw [isZero32_eq hx,decide_not]

theorem ge32 {x y : ℕ} (hx : x < 2^32) (hy : y < 2^32) :
    taken (bit (Cmp.ge.on 32 false x y)) = decide (y ≤ x) := by
  simp only [taken_bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_le]

end PtxSym.Block.Scalar.IntOp
