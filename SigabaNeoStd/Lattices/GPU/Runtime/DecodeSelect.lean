import SigabaNeoStd.GPU.PTX.DecodeGen
import SigabaNeoStd.Lattices.GPU.Runtime.Images

/-! Checked decoding of the runtime selector for packed word arrays. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 50000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 40000000
attribute [local cbv_eval] commasStep

certify_ptx select from SelectText entry "lattice_rt_select" stage "all" 1

end SigabaNeo.Lattices.GPU.Runtime
