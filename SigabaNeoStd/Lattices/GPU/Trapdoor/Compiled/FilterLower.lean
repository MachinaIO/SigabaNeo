import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterScale

/-! # Acceptance and tie after the lower-bound comparison -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}


theorem compareLower (u : At a P t) (d : Defined l h (a.index b)) :
    Step a P t M N (a.lower l h b v p)
      (a.result b v p (if detected l h (a.index b) p = 1 then some true else none)) := by
  refine protectedPath (path:=.read (.block 19 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
  intro saved
  cases a
  all_goals
    refine path%[rfl,⟨rfl,(d.squares 1 (by decide)).1.defined⟩,⟨rfl,(d.squares 2 (by decide)).1.defined⟩,
        ⟨rfl,(d.squares 3 (by decide)).1.defined⟩,⟨rfl,(d.squares 4 (by decide)).1.defined⟩,
        ⟨rfl,(d.squares 5 (by decide)).1.defined⟩,⟨rfl,(d.squares 6 (by decide)).1.defined⟩,
        ⟨rfl,(d.squares 7 (by decide)).1.defined⟩,⟨rfl,(d.squares 8 (by decide)).1.defined⟩,
        ⟨rfl,(d.squares 9 (by decide)).1.defined⟩,⟨rfl,(d.squares 10 (by decide)).1.defined⟩,
        ⟨rfl,(d.squares 11 (by decide)).1.defined⟩,⟨rfl,(d.squares 12 (by decide)).1.defined⟩,
        ⟨rfl,(d.squares 13 (by decide)).1.defined⟩,⟨rfl,(d.squares 14 (by decide)).1.defined⟩,1,⟨rfl,cvtNext p⟩,
        ⟨rfl,?_⟩,2,rfl,rfl,rfl,congrArg some ?_,?_]
  all_goals first | exact d.lower.defined | exact lowerZero d | exact decision _ _ |
    exact decisionZero | exact kept% 3 | exact kept% 1

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
