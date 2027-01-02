import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterScale

/-! # The upper-first comparison and the early rejection branch -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}

theorem rejectUpper (u : At a P t) (d : Defined l h (a.index b))
    (e : decide (rejected l h (a.index b) p = 1) = true) :
    Step a P t M N (a.upper l h b v p) (a.result b v p (some false)) := by
  have jump : taken (rejected l h (a.index b) p) = true := (flag_test ..).trans e
  cases a
  · refine protectedPath (path:=.read (.block 7 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,3,⟨rfl,d.factor⟩,⟨rfl,d.upper.defined⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some jump,rfl,rfl,kept% 4]
  · refine protectedPath (path:=.read (.block 7 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,3,⟨rfl,d.factor⟩,⟨rfl,d.upper.defined⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some jump,rfl,rfl,kept% 4]
  · refine protectedPath (path:=.read (.block 3 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,⟨rfl,upperZero d⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some ((jumpZero.trans e)),rfl,rfl,kept% 2]
  · refine protectedPath (path:=.read (.block 3 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,⟨rfl,upperZero d⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some ((jumpZero.trans e)),rfl,rfl,kept% 2]

theorem passUpper (u : At a P t) (d : Defined l h (a.index b))
    (e : decide (rejected l h (a.index b) p = 1) = false) :
    Step a P t M N (a.upper l h b v p) (a.lower l h b v p) := by
  have jump : taken (rejected l h (a.index b) p) = false := (flag_test ..).trans e
  cases a
  · refine protectedPath (path:=.read (.block 7 []
          (.branch false .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,3,⟨rfl,d.factor⟩,⟨rfl,d.upper.defined⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some jump,rfl,rfl,kept% 6]
  · refine protectedPath (path:=.read (.block 7 []
          (.branch false .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,3,⟨rfl,d.factor⟩,⟨rfl,d.upper.defined⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some jump,rfl,rfl,kept% 6]
  · refine protectedPath (path:=.read (.block 3 []
          (.branch false .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,⟨rfl,upperZero d⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some ((jumpZero.trans e)),rfl,rfl,kept% 3]
  · refine protectedPath (path:=.read (.block 3 []
          (.branch false .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,⟨rfl,upperZero d⟩,⟨rfl,cvtPrefix p⟩,1,congrArg some ((jumpZero.trans e)),rfl,rfl,kept% 3]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
