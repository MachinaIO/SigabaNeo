import SigabaNeoStd.GPU.PTX.DecodeGen
import SigabaNeoStd.Lattices.GPU.Artifacts.Project32

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx project32 from Project32Text entry "_Z34raw_modulus_conversion_rows_kernelIjEv13RawCrtSourcesS0_PK25ModulusConversionMetadatammmmb" stage "defs" 4 native_args

end SigabaNeo.Lattices.GPU
