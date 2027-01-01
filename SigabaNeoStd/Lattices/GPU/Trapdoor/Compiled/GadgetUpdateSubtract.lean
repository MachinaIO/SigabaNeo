import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBlocks

/-!
# Two-word arithmetic for gadget_kernel

`GadgetStream::sample` in `cuda/gaussian.cuh` keeps its running value in two 64-bit words.
The compiled kernel subtracts a two-word value from it with a borrow chain through 128-bit
registers, and adds a small constant to it with a carry chain.

The scaled subtraction is shared by the digit update and the floor correction.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open LiftFix (lo hi widen)
open Distance (product_low product_split)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The borrow chain -/

/-- The borrow chain of a two-word integer minus a two-word integer. -/
theorem sub_pair (X Y : ℤ) :
    LiftFix.narrow.apply [(AluOp.sub 128).apply [widen.apply [lo X],widen.apply [lo Y]]] =
      lo (X - Y) ∧
    LiftFix.narrow.apply [(AluOp.sub 128).apply [widen.apply [hi X],(AluOp.add 128).apply
      [widen.apply [hi Y],(AluOp.sub 128).apply [1,(AluOp.setp .ge 128 false).apply
        [widen.apply [lo X],widen.apply [lo Y]]]]]] = hi (X - Y) := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,ofInt,lo,hi,Bool.false_eq_true,ite_false]
  constructor
  · omega
  · split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega

/-- A two-word integer minus a signed 64-bit integer times an unsigned factor. The low word
of the product is one multiplication, and its high word is the unsigned high word corrected
by the sign mask times the factor. -/
theorem sub_scaled (X : ℤ) {j : ℤ} {D : ℕ} (hj : -2^63 ≤ j ∧ j < 2^63) (hD : D < 2^63) :
    LiftFix.narrow.apply [(AluOp.sub 128).apply [widen.apply [lo X],
      widen.apply [(AluOp.mulLo 64).apply [lo j,D]]]] = lo (X - j * D) ∧
    LiftFix.narrow.apply [(AluOp.sub 128).apply [widen.apply [hi X],(AluOp.add 128).apply
      [widen.apply [(AluOp.add 64).apply [(AluOp.mulHi 64 false).apply [lo j,D],
        (AluOp.mulLo 64).apply [(AluOp.shr 64 true).apply [lo j,63],D]]],
       (AluOp.sub 128).apply [1,(AluOp.setp .ge 128 false).apply [widen.apply [lo X],
        widen.apply [(AluOp.mulLo 64).apply [lo j,D]]]]]]] = hi (X - j * D) := by
  rw [product_split hj hD,product_low hj]
  exact sub_pair X (j * D)

/-! ## The carry chain -/

/-- The carry chain of a two-word integer plus a 64-bit constant. -/
theorem add_word (X : ℤ) {a : ℕ} (ha : a < 2^64) :
    LiftFix.narrow.apply [(AluOp.add 128).apply [widen.apply [lo X],widen.apply [a]]] =
      lo (X + a) ∧
    LiftFix.narrow.apply [(AluOp.add 128).apply [widen.apply [hi X],(AluOp.add 128).apply
      [widen.apply [0],(AluOp.setp .ge 128 false).apply [(AluOp.add 128).apply
        [widen.apply [lo X],widen.apply [a]],18446744073709551616]]]] = hi (X + a) := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,ofInt,lo,hi,Bool.false_eq_true,ite_false]
  constructor
  · omega
  · split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega

/-- The two words of a natural number below `2^64`. -/
theorem words_small {X : ℤ} {m : ℕ} (h : X = m) (hm : m < 2^64) : lo X = m ∧ hi X = 0 := by
  subst h
  unfold lo hi ofInt
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
