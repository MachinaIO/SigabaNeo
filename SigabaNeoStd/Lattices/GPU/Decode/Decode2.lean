import SigabaNeoStd.GPU.PTX.DecodeGen
import SigabaNeoStd.Lattices.GPU.Artifacts.RnsDecode2Limb

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx rnsDecode2Limb from RnsDecode2LimbText entry "bgv_rns_decode_2limb" stage "all" 1

end SigabaNeo.Lattices.GPU
