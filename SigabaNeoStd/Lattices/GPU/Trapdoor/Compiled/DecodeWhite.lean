import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteSteps0
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteSteps1
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteSteps2

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx_calls white from WhiteText
  entry "_ZN6sigaba4mp1212white_kernelENS0_5ShapeEPKmPNS0_8ProposalE"
  stage "final" 3

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
