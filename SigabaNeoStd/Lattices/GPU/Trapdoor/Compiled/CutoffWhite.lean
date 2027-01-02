import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffReturn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs

/-! # Inlined cutoff calls in the white kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 98000
set_option maxHeartbeats 40000000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

def whiteCall : Call :=
  ⟨⟨1120,994⟩,1111,(fun i => 990-i),some 348,none⟩

theorem white_call : whiteCall.Listing white_kernel.body := by
  refine ⟨by decide +kernel,(by decide : 348 < 994),trivial,?_,rfl,
    ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩,?_,rfl,rfl,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩
  · intro i hi
    interval_cases i <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
