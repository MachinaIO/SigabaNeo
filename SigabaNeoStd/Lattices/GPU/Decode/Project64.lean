import SigabaNeoStd.Lattices.GPU.Decode.Project64Body
import SigabaNeoStd.Lattices.GPU.Decode.Project64Steps6

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx project64 from Project64Text entry "_Z34raw_modulus_conversion_rows_kernelImEv13RawCrtSourcesS0_PK25ModulusConversionMetadatammmmb" stage "final" 7 native_args

end SigabaNeo.Lattices.GPU
