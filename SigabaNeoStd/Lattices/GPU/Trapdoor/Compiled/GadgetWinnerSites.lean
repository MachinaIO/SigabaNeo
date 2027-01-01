import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinnerSteps

/-!
# Winner selection in the common gadget ballot
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def site : Site := ⟨506,2612,438,279,439⟩

theorem site_code (base w : ℕ) : site.Code (kernel base w).body := rfl

theorem fresh : site.Fresh := by decide

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
