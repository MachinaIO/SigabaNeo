import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterSite

/-! # The first fourteen directed squarings in each filter -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}


theorem squareUpper (u : At a P t) (d : Defined l h (a.index b)) :
    Step a P t M N (a.powers l h b v p) (a.upper l h b v p) := by
  refine protectedPath (path:=.read (.block 14 [] .stop) .stop) u (fun _ => Iff.rfl) ?_
  intro s
  cases a
  all_goals
    refine path%[rfl,
      ⟨rfl,(d.squares 1 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 2 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 3 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 4 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 5 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 6 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 7 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 8 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 9 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 10 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 11 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 12 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 13 (by decide)).2.defined⟩,
      ⟨rfl,(d.squares 14 (by decide)).2.defined⟩,
      rfl,rfl,rfl,rfl,?_]
    first | exact kept% 4 | exact kept% 2

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
