import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpTotals
import SigabaNeoStd.Lattices.GPU.Trapdoor.Bounds

/-! # Centered input words and rectangular extents -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

theorem extent_eq {s : Shape} (h : s.Valid) : IntOp.wide s.n s.width = s.cells := by
  rw [wide_eq (by have := h.n_le; omega) (by have := h.width_le; omega),Nat.mul_comm]
  rfl

def centeredCode (a : ℕ) :=
  let d := if bit (Cmp.gt.on 32 false a 1006632960) = 0 then (0:ℕ) else 2013265921
  ofInt 64 (Lachesis.toInt 32 (ofInt 32 ((a:ℤ)-d)))

theorem center_eq {a : ℕ} (ha : a < 2^32) : centeredCode a = lo (Recovery.centered a) := by
  have e := Recovery.centerCode_eq ha
  rw [Recovery.centerCode,narrow_eq ha] at e
  exact e

theorem center_bound (a : ℕ) : |Recovery.centered a| < 2^63 := by
  unfold Recovery.centered Lachesis.toInt
  rw [abs_lt]
  split <;> omega

theorem recover_bound {a : ℕ} (ha : a < 2^32) (b : ℕ) : |Recovery.recover a b| < 2^63 := by
  have := Nat.mod_lt (9*((a+aux+2^32-b)%2^32)) (by decide : 0 < aux)
  unfold Recovery.recover Recovery.reconstruct main aux
  unfold aux at this
  rw [abs_lt]
  dsimp only
  split <;> omega

def wordPairRaw (lo hi : ℕ) :=
  let a := lo
  let b := AluOp.apply (.add 32) [a,1811939329]
  let d := AluOp.apply (.sub 32) [b,hi]
  let x := AluOp.apply (.mulWide 32 false) [d,9]
  let k := Recovery.reduceCode aux 3416063705287649453 x
  let j := AluOp.apply (.mulLo 64) [k,2013265921]
  AluOp.apply (.add 64) [j,extend lo]

def wordSign (r : ℕ) :=
  let t := AluOp.apply (.setp .gt 64 false) [r,1823957850997653504]
  let e := AluOp.apply (.add 64) [r,14798828371714244607]
  AluOp.apply .selp [e,r,t]

theorem wordPairCode_eq {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    wordSign (wordPairRaw a b) = lo (Recovery.recover a b) := by
  have e := Recovery.dualCode_eq ha hb
  unfold Recovery.dualCode at e
  rw [show AluOp.apply (.cvt 32 64 false) [a] = IntOp.narrow a from rfl,narrow_eq ha] at e
  unfold wordPairRaw wordSign
  rw [extend_eq ha]
  exact e

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
