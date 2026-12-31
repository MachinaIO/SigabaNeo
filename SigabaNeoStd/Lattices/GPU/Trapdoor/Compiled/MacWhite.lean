import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs

/-!
# Cutoff positions in `white`
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 18000000
set_option maxRecDepth 85000

def white : Site := ⟨733,650⟩

theorem white_cutoff : Cutoff.Code white white_kernel.body := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
