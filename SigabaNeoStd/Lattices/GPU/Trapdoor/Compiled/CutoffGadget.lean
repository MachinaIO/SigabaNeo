import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffReturn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-! # Inlined cutoff calls in the gadget kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 98000
set_option maxHeartbeats 40000000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

def gadgetCall : Call :=
  ⟨⟨1744,1519⟩,1734,(fun i => 1515-i),some 873,some 203⟩

theorem gadget_call : gadgetCall.Listing gadget_kernel.body := by
  refine ⟨by decide +kernel,(by decide : 873 < 1519),(by decide : 203 < 1519),?_,⟨rfl,rfl⟩,
    ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩,?_,rfl,⟨rfl,rfl⟩,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩
  · intro i hi
    interval_cases i <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
