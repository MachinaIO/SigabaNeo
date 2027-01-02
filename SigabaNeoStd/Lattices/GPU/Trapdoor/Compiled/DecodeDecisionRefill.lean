import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillSteps0
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillSteps1
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillSteps2
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillSteps3

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx_calls decision_refill from DecisionRefillText
  entry "_ZN6sigaba4mp1215decision_kernelILb0EEEvNS0_5ShapeEPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj"
  stage "final" 4

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
