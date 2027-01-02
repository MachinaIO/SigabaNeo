import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterInputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterSite
import SigabaNeoStd.GPU.PTX.Block.Complete

/-! # The two rounded reciprocals of a factored denominator -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {a b : ℕ}

def divisors (a b : ℕ) :=
  point 558 [(469,a/2^64),(470,a%2^64),(471,b/2^64),(472,b%2^64)]

def reciprocalPair (a b : ℕ) :=
  point 579 [(493,(denominator a b).1),(483,(denominator a b).2)]

theorem divide (u : At .gadget P t)
    (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128) :
    Preserves P t 473 blank blank M N (divisors a b) (reciprocalPair a b) := by
  have ah : a/2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr ha.2
  have bh : b/2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb.2
  have al : a%2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have bl : b%2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have f := splitWord_eq ha.2
  have g := splitWord_eq hb.2
  have m := (mul f.1 g.1 (((Span.split ha.2).1.prod
    (Span.split hb.2).1).range (by decide) (by decide))).1
  have n := (mul f.2 g.2 (((Span.split ha.2).2.prod
    (Span.split hb.2).2).range (by decide) (by decide))).2
  have d := (denominator_eq ha hb).1
  refine protectedPath (path:=.read (.block 21 [] .stop) .stop) u (fun _ => Iff.rfl) ?_
  intro saved
  exact path%[rfl,⟨rfl,downCast bl⟩,⟨rfl,downCast bh⟩,⟨rfl,(with64 bh).1⟩,
    ⟨rfl,alu_defined g.1⟩,⟨rfl,downCast al⟩,⟨rfl,downCast ah⟩,⟨rfl,(with64 ah).1⟩,
    ⟨rfl,alu_defined f.1⟩,⟨rfl,alu_defined m⟩,1,⟨rfl,alu_defined d.2⟩,
    ⟨rfl,upCast bl⟩,⟨rfl,upCast bh⟩,⟨rfl,(with64 bh).2⟩,
    ⟨rfl,alu_defined g.2⟩,⟨rfl,upCast al⟩,⟨rfl,upCast ah⟩,⟨rfl,(with64 ah).2⟩,
    ⟨rfl,alu_defined f.2⟩,⟨rfl,alu_defined n⟩,⟨rfl,alu_defined d.1⟩,rfl,rfl,kept% 2]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
