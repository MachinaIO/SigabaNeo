import SigabaNeoStd.GPU.PTX.DecodeGen
import SigabaNeoStd.Lattices.GPU.Runtime.Images

/-! Checked decoding of the runtime `uniform_interval_sample` kernel. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 110000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 80000000
attribute [local cbv_eval] commasStep

certify_ptx uniformIntervalSample from UniformIntervalSampleText entry "lattice_rt_uniform_interval_sample" stage "all" 1

end SigabaNeo.Lattices.GPU.Runtime
