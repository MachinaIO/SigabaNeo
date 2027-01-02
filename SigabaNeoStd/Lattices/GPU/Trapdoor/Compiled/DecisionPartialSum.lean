import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partials
import SigabaNeoStd.GPU.PTX.Block.DoubleWordSum

/-! # Summing a grid-stride sequence of 128-bit tiles -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord

set_option maxRecDepth 32768
set_option maxHeartbeats 5200000


def reads (tiles i : ℕ) := (tiles+255-i)/256

def subtotal (tiles : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (reads tiles i), f (i+256*k)

variable {tiles i : ℕ}

theorem idle (h : tiles ≤ i) (f : ℕ → ℤ) : subtotal tiles f i = 0 := by
  simp [subtotal,show reads tiles i = 0 by unfold reads;omega]

theorem active (h : i < tiles) (f : ℕ → ℤ) :
    subtotal tiles f i = f i + subtotal tiles f (i+256) := by
  rw [subtotal,subtotal,show reads tiles i = reads tiles (i+256)+1 by unfold reads;omega,
    Finset.sum_range_succ',add_comm]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_succ]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg f (by omega)

def residue (x : ℤ) := (x % 2^128).toNat

theorem limb_pair (x : ℤ) : (lo x,hi x) = DoubleWord.limbs (residue x) := by
  apply Prod.ext <;> simp only [DoubleWord.limbs,residue,DoubleWord.base,lo,hi] <;> omega

theorem combine (x y : ℤ) :
    DoubleWord.sum (lo x,hi x) (lo y,hi y) = (lo (y+x),hi (y+x)) := by
  rw [limb_pair,limb_pair,limb_pair,DoubleWord.sum_eq
    (by unfold residue DoubleWord.base;omega) (by unfold residue DoubleWord.base;omega)]
  congr 1
  unfold residue DoubleWord.base
  omega

theorem addLo (x y : ℤ) : (DoubleWord.sum (lo x,hi x) (lo y,hi y)).1 = lo (y+x) :=
  congrArg Prod.fst (combine x y)

theorem addHi (x y : ℤ) : (DoubleWord.sum (lo x,hi x) (lo y,hi y)).2 = hi (y+x) :=
  congrArg Prod.snd (combine x y)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
