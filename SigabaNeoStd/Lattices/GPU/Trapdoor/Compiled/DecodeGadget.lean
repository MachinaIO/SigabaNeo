import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetSteps0
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetSteps1
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetSteps2
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetSteps3
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetSteps4

/-! Checked decoding of `gadget` and its device calls. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx_calls gadget from GadgetText entry "_ZN6sigaba4mp1213gadget_kernelEPKNS0_8ProposalEPKjPKmPNS0_4WorkEPNS0_6OutputE" stage "final" 5

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
