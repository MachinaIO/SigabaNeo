import SigabaNeoStd.Lattices.GPU.Decode.TableModUpBody
import SigabaNeoStd.Lattices.GPU.Decode.TableModUpSteps7

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx tableModUp from TableModUpText entry "lattice_rns_mod_up_64" stage "final" 8

end SigabaNeo.Lattices.GPU
