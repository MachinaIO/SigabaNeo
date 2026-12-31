import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-!
# Cutoff positions in `decision_refill`
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 18000000
set_option maxRecDepth 85000

def decisionRefill0 : Site := ⟨1133,933⟩

theorem decisionRefill0_cutoff : Cutoff.Code decisionRefill0 decision_refill_kernel.body := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

def decisionRefill1 : Site := ⟨2607,2294⟩

theorem decisionRefill1_cutoff : Cutoff.Code decisionRefill1 decision_refill_kernel.body := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
