import SigabaNeoStd.GPU.PTX.DecodeGen
import SigabaNeoStd.Lattices.GPU.Artifacts.GaussianSample

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx gaussianSample from GaussianSampleText entry "tfhe_gaussian_sample" stage "all" 1

end SigabaNeo.Lattices.GPU
