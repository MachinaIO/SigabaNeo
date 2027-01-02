import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Inputs

/-! # Normal ranges for the runtime distance and denominator -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 650000


set_option exponentiation.threshold 512

variable {d k j a b l h : ℕ} {x y : ℝ}

theorem separated (t : Span j k x) (hj : j ≤ 392) : Separated x :=
  t.imp_right fun p => (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hj)).trans p.1

theorem whiteEnds (hk : k < 64) (hd : d < 2^64) :
    Endpoints (white d k).1 (white d k).2 := by
  obtain ⟨words,lo,hi⟩ := based_eq hk (fromWord_eq hd) (word_value hd)
  exact ⟨_,_,words,separated lo (by decide),separated hi (by decide)⟩

theorem gadgetEnds (hk : k < 64) (hd : d < 2^192)
    (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128) :
    Endpoints (PTX.gadget d a b k).1 (PTX.gadget d a b k).2 := by
  obtain ⟨_,lo,hi⟩ := based_eq hk (tripleWord_eq hd) (Span.triple hd)
  obtain ⟨_,al,ah⟩ := denominator_eq ha hb
  refine ⟨_,_,PTX.gadget_eq hd ha hb hk,?_,?_⟩
  all_goals simp only [Argument.data, bounds, Nat.cast_pow, Nat.cast_ofNat]
  · exact separated (lo.prod al).rnd.1 (by decide)
  · exact separated (hi.prod ah).rnd.2 (by decide)

/-- The two high words can be arbitrary, even if the upper increment wrapped. -/
theorem decisionEnds (hl : l < 2^64) (hh : h < 2^64) :
    Endpoints (shr (fromWord .rm l) 32) (shr (fromWord .rp h) 32) := by
  have a := shrink (fromWord_eq hl).1 (word_value hl).1 (k:=32) (by decide)
  have b := shrink (fromWord_eq hh).2 (word_value hh).2 (k:=32) (by decide)
  exact ⟨_,_,⟨a.1,b.1⟩,separated a.2 (by decide),separated b.2 (by decide)⟩

theorem downCast (ha : a < 2^64) :
    (AluOp.fcvt (.int 64 false) f64 1 1 .rm false false false).unspec [a] = none :=
  fromDefined (fromWord_eq ha).1

theorem upCast (ha : a < 2^64) :
    (AluOp.fcvt (.int 64 false) f64 1 1 .rp false false false).unspec [a] = none :=
  fromDefined (fromWord_eq ha).2

theorem widthCast (hk : k < 64) : (toDouble 64).unspec [2^k] = none :=
  cvt_defined (cvt_power hk)

theorem with64 (ha : a < 2^64) :
    (PTX.alu .mul .rn).unspec [fromWord .rm a,0x43f0000000000000] = none ∧
    (PTX.alu .mul .rn).unspec [fromWord .rp a,0x43f0000000000000] = none := by
  have w := fromWord_eq ha
  have s := (Span.int ha).rnd
  exact ⟨alu_defined (up64 w.1 s.1),alu_defined (up64 w.2 s.2)⟩

theorem with128 (ha : a < 2^64) :
    (PTX.alu .mul .rn).unspec [fromWord .rm a,0x47f0000000000000] = none ∧
    (PTX.alu .mul .rn).unspec [fromWord .rp a,0x47f0000000000000] = none := by
  have w := fromWord_eq ha
  have s := (Span.int ha).rnd
  exact ⟨alu_defined (up128 w.1 s.1),alu_defined (up128 w.2 s.2)⟩

theorem scaled (hk : k < 64) (r : Pair (a,b) (x,y)) (s : Span 1 193 x ∧ Span 1 193 y) :
    RealWord (byWidth a k) ∧ RealWord (byWidth b k) ∧
    RealWord (based a b k).1 ∧ RealWord (based a b k).2 := by
  have m := (based_eq hk r s).1
  exact ⟨⟨_,_,(byWidth_eq r.1 s.1 hk).1⟩,⟨_,_,(byWidth_eq r.2 s.2 hk).1⟩,
    ⟨_,_,m.1⟩,⟨_,_,m.2⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
