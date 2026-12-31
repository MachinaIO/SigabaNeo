import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumnBounds
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrial

/-!
# The two parameter sets of the compiled scalar reader
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open White.Candidate (bucketOf prefixOf)
open White.Offer (lead)
open Scalar

set_option exponentiation.threshold 512


open Column (radix weight Bounded)

def lift (v : ZMod 2013265921) : Params :=
  ⟨3,-(v.val:ℤ),2013265921,normAt 2 30,1⟩

def digit (i : ℕ) (x : ℤ) : Params :=
  ⟨2,x * (2:ℤ)^(i+1),normAt 2 (i+1),normAt 2 (i+1),normAt 2 i⟩

theorem lift_matches (v : ZMod 2013265921) :
    Matches (lift v) (Source.lift radix v) := by
  refine ⟨⟨Nat.le_refl 3,?_,?_,?_,?_⟩,Column.lift_width,Gates.lift_ready radix v⟩
  · have := v.val_lt
    change |-(v.val:ℤ) / 2013265921| ≤ 2^40
    rw [abs_le]
    omega
  · exact ⟨by exact Nat.succ_pos _,show 2013265921 < 2^63 by decide⟩
  · exact ⟨normAt_pos _ _,(normAt_lt radix.base radix.minimal).trans (by decide)⟩
  · exact ⟨Nat.one_pos,show 1 < 2^64 by decide⟩

theorem digit_matches (i : ℕ) (hi : i < 30) (x : ℤ) (hx : Bounded (i+1) x) :
    Matches (digit i x) (Source.digit 2 i x radix.base (weight i hi)) := by
  have d := normAt_lt radix.base (weight i hi)
  refine ⟨⟨show 2 ≤ 3 by decide,?_,⟨normAt_pos _ _,d⟩,
    ⟨normAt_pos _ _,d.trans (by decide)⟩,?_⟩,
    Candidate.digit_half,Gates.digit_ready radix hi x hx⟩
  · change |x * (2:ℤ)^(i+1) / (normAt 2 (i+1):ℤ)| ≤ 2^40
    rw [← floor_center,abs_le]
    have small := abs_le.mp (digit_ratio 2 i x hx)
    constructor
    · apply Int.le_floor.mpr
      push_cast
      push_cast at small
      linarith
    · apply Int.floor_le_iff.mpr
      push_cast
      push_cast at small
      linarith
  · have b := normAt_lt radix.base
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ i)).trans_lt (weight i hi))
    exact ⟨normAt_pos _ _,b.trans (by decide)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
