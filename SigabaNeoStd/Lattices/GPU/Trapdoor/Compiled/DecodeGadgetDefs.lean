import SigabaNeoStd.GPU.PTX.DecodeCallsGen

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def GadgetText : String := include_str ".." / "cuda" / "generated" / "gadget.ptx"

def gadgetArt : Artifact := ⟨"_ZN6sigaba4mp1213gadget_kernelEPKNS0_8ProposalEPKjPKmPNS0_4WorkEPNS0_6OutputE", GadgetText.toUTF8⟩

certify_ptx_calls gadget from GadgetText entry "_ZN6sigaba4mp1213gadget_kernelEPKNS0_8ProposalEPKjPKmPNS0_4WorkEPNS0_6OutputE" stage "defs" 5

/-- Instruction count for the decoded binary gadget sampler, including its terminal exit. -/
theorem gadget_length : gadget_kernel.body.length = 5177 := rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
