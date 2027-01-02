import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterSite

/-! # All five Horner steps in the four decoded kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}


theorem polynomial (u : At a P t) (d : Defined l h (a.index b)) :
    Step a P t M N (a.polynomial l h b v p) (a.powers l h b v p) := by
  refine protectedPath (path:=.read (.block 42 [] .stop) .stop) u (fun _ => Iff.rfl) ?_
  intro s
  cases a
  all_goals
    refine path%[rfl,
    1,⟨rfl,(d.up 5 (by decide) (by decide)).defined⟩,⟨rfl,(d.upNeg 5 (by decide) (by decide)).defined⟩,
    1,⟨rfl,(d.horner 1 (by decide)).1.defined⟩,
    1,⟨rfl,(d.down 5 (by decide) (by decide)).defined⟩,⟨rfl,(d.downNeg 5 (by decide) (by decide)).defined⟩,
    1,⟨rfl,(d.horner 1 (by decide)).2.defined⟩,
    1,⟨rfl,(d.up 4 (by decide) (by decide)).defined⟩,⟨rfl,(d.upNeg 4 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 2 (by decide)).1.defined⟩,
    1,⟨rfl,(d.down 4 (by decide) (by decide)).defined⟩,⟨rfl,(d.downNeg 4 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 2 (by decide)).2.defined⟩,
    1,⟨rfl,(d.up 3 (by decide) (by decide)).defined⟩,⟨rfl,(d.upNeg 3 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 3 (by decide)).1.defined⟩,
    1,⟨rfl,(d.down 3 (by decide) (by decide)).defined⟩,⟨rfl,(d.downNeg 3 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 3 (by decide)).2.defined⟩,
    1,⟨rfl,(d.up 2 (by decide) (by decide)).defined⟩,⟨rfl,(d.upNeg 2 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 4 (by decide)).1.defined⟩,
    1,⟨rfl,(d.down 2 (by decide) (by decide)).defined⟩,⟨rfl,(d.downNeg 2 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 4 (by decide)).2.defined⟩,
    1,⟨rfl,(d.up 1 (by decide) (by decide)).defined⟩,⟨rfl,(d.upNeg 1 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 5 (by decide)).1.defined⟩,
    1,⟨rfl,(d.down 1 (by decide) (by decide)).defined⟩,⟨rfl,(d.downNeg 1 (by decide) (by decide)).defined⟩,
    ⟨rfl,(d.horner 5 (by decide)).2.defined⟩,
    rfl,rfl,rfl,rfl,?_]
    first | exact kept% 4 | exact kept% 2

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
