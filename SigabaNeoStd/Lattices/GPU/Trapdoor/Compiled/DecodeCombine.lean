import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the combine entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def CombineText : String := include_str ".." / "cuda" / "generated" / "combine.ptx"

def combineArt : Artifact := ⟨"_ZN6sigaba4mp1214combine_kernelEPKjPj", CombineText.toUTF8⟩

certify_ptx combine from CombineText entry "_ZN6sigaba4mp1214combine_kernelEPKjPj" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
