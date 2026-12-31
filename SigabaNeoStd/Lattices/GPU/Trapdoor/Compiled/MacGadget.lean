import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# Cutoff positions in `gadget`
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 18000000
set_option maxRecDepth 85000

def gadget0 : Site := ⟨998,871⟩

theorem gadget0_cutoff : Cutoff.Code gadget0 gadget_kernel.body := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

def gadget1 : Site := ⟨3461,3081⟩

theorem gadget1_cutoff : Cutoff.Code gadget1 gadget_kernel.body := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
