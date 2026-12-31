import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the subtract entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def SubtractText : String := include_str ".." / "cuda" / "generated" / "subtract.ptx"

def subtractArt : Artifact := ⟨"_ZN6sigaba4mp1215subtract_kernelEPj", SubtractText.toUTF8⟩

certify_ptx subtract from SubtractText entry "_ZN6sigaba4mp1215subtract_kernelEPj" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
