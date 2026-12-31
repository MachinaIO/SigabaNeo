import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the finish entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def FinishText : String := include_str ".." / "cuda" / "generated" / "finish.ptx"

def finishArt : Artifact := ⟨"_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE", FinishText.toUTF8⟩

certify_ptx finish from FinishText entry "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
