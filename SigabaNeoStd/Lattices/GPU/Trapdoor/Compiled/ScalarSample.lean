import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarResolveSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Reader

/-!
# The exact scalar decision on raw tape words
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Sample
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Resolve (Bounds)
set_option exponentiation.threshold 512

/-- The packed argument list uses the low word first, at all three sites. -/
def pack (v i d a b w : ℕ) (r : Word64) (u : Words64 3) :=
  Arguments.list [v,i,r.val/2^38,d%2^64,d/2^64,a,b,w,(u 0).val,(u 1).val,(u 2).val]

variable {v i d a b w : ℕ} {r : Word64} {u : Words64 3}

theorem distance : Resolve.distance (pack v i d a b w r u) = d :=
  Arguments.halves d

theorem numerator : Resolve.numerator (pack v i d a b w r u) = d*d := by
  rw [Resolve.numerator,distance]

theorem denominator (ha : a < 2^64) (hb : b < 2^64) (hw : w < 2^64) :
    Resolve.denominator (pack v i d a b w r u) = a*b*(w*w) := by
  unfold Resolve.denominator
  rw [Arguments.factor_eq ha hb,Arguments.square_eq hw]
  rfl

theorem bounds (hi : i < 16) (hd : d < 2^128) (ha : a < 2^64)
    (hb : b < 2^64) (hw : w < 2^64) (hm : a*b*(w*w) < 2^249) :
    Bounds (pack v i d a b w r u) := by
  constructor
  · exact hi.le.trans (show 16 ≤ 31 by decide)
  · change r.val/2^38 < 2^26
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact r.isLt
  · exact Nat.mod_lt d (by decide)
  · change d/2^64 < 2^64
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hd
  · rwa [denominator ha hb hw]
  · intro j hj
    interval_cases j
    · exact (u 0).isLt
    · exact (u 1).isLt
    · exact (u 2).isLt

theorem accept {e : Argument} {h : ℕ} [NeZero h] (extra : Word64)
    (hd : d < 2^128) (ha : a < 2^64) (hb : b < 2^64) (hw : w < 2^64)
    (num : e.numerator = d*d) (den : e.denominator = a*b*(w*w)) :
    Resolve.accept (pack v i d a b w r u) =
      decide ((decode h (r,extra,triple u)).2.2.2.val < Geometric.resolve e i) := by
  have lim : d*d < 2^256 := by
    change d*d < 2^128 * 2^128
    exact Nat.mul_lt_mul_of_lt_of_lt hd hd
  unfold Resolve.accept Resolve.threshold Resolve.ratio Geometric.resolve
  rw [numerator,denominator ha hb hw,num,den,Nat.mod_eq_of_lt lim]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Sample
