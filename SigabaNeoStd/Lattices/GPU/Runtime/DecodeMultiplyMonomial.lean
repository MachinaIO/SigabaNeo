import SigabaNeoStd.GPU.PTX.DecodeGen
import SigabaNeoStd.Lattices.GPU.Runtime.Images

/-! Checked decoding of the runtime `multiply_monomial` kernel. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 110000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 80000000
attribute [local cbv_eval] commasStep

certify_ptx multiplyMonomial from MultiplyMonomialText entry "lattice_rt_multiply_monomial" stage "all" 1

end SigabaNeo.Lattices.GPU.Runtime
