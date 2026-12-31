import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the uniform entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def UniformText : String := include_str ".." / "cuda" / "generated" / "uniform.ptx"

def uniformArt : Artifact := ⟨"_ZN6sigaba4mp1214uniform_kernelEPNS0_3KeyEPKm", UniformText.toUTF8⟩

certify_ptx uniform from UniformText entry "_ZN6sigaba4mp1214uniform_kernelEPNS0_3KeyEPKm" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
