import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillPosSteps0
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillPosSteps1
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillPosSteps2
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillPosSteps3

/-! Checked decoding of `decision_refill` for split bases and its device calls. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx_calls decision_refill_pos from DecisionRefillPosText entry "_ZN6sigaba4mp1215decision_kernelILb0EEEvPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj" stage "final" 4

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
