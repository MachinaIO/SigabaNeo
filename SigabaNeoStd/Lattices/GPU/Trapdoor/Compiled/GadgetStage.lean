import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetProbe
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFloor
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryLayout

/-!
# Common state at a draw of the gadget sampler

The loop index determines which input is selected. The initialization,
the candidate and the exact comparison compute the denominator or
its factors independently. They share the same register invariant.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Geometric

/-- Loop-carried values, including the high word of the signed accumulator. -/
structure LoopState where
  i : ℕ
  weight : ℕ
  norm : ℕ
  x : ℤ
  v : ZMod 2013265921
  scale : ℕ

def extraCount (base w : ℕ) := w - Nat.clog base 2013265921

def before (i e : ℕ) := (decide (i < e)).toNat

def scaleAt (base j : ℕ) := base^(Nat.clog base 2013265921+j) % 2013265921

namespace LoopState

def divisor (s : LoopState) (e : ℕ) :=
  if s.i < e then 1 else if s.i = e then 2013265921 else s.norm

def numerator (s : LoopState) (e : ℕ) : ℤ :=
  if s.i < e then 0 else if s.i = e then -s.v.val else s.x * s.weight

def first (s : LoopState) (e : ℕ) := if s.i < e then 1 else s.norm
def second (s : LoopState) (e : ℕ) := if e < s.i then s.norm-s.weight*s.weight else 1

def half (s : LoopState) (base e : ℕ) :=
  if s.i < e then gadgetHalf base else
    if s.i = e then liftHalf base (last base) else digitHalf base

/-- The loop registers and the operands of the corresponding scalar request. -/
structure Ready (s : LoopState) (base w : ℕ) (p : Trial.Params) : Prop where
  width : w ≤ 60
  index : s.i < w
  power : s.weight < 2013265921
  length : s.norm < 2^63
  modScale : s.scale < 2013265921
  valid : Trial.Valid p
  bits : p.g = gLog base
  num : s.numerator (extraCount base w) = p.x
  den : s.divisor (extraCount base w) = p.D
  a : s.first (extraCount base w) = p.a
  b : s.second (extraCount base w) = p.b
  h : s.half base (extraCount base w) = 2^p.k
  magnitude : |p.x| < 2^127
  ratio : |(p.x:ℝ) / p.D| ≤ 2^39

end LoopState

theorem column_le (base : ℕ) {w : ℕ} (hw : w ≤ 60) : columnWords base w ≤ 2184 := by
  have le : columnStep base (Nat.clog base 2013265921 - 1) ≤ 2 := by
    unfold columnStep
    apply max_le
    all_goals unfold stepWords; split <;> decide
  unfold columnWords
  have := Nat.mul_le_mul (show 576 + 8*w ≤ 1056 by omega) le
  omega

theorem pred_lt (i e : ℕ) : before i e < 2^64 := by
  unfold before
  cases decide (i < e) <;> decide

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
