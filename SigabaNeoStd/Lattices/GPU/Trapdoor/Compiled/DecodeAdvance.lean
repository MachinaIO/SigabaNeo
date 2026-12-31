import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the advance entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def AdvanceText : String := include_str ".." / "cuda" / "generated" / "advance.ptx"

def advanceArt : Artifact := ⟨"_ZN6sigaba4mp1214advance_kernelEPNS0_4WorkE", AdvanceText.toUTF8⟩

certify_ptx advance from AdvanceText entry "_ZN6sigaba4mp1214advance_kernelEPNS0_4WorkE" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
