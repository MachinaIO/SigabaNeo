import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the roots entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def RootsText : String := include_str ".." / "cuda" / "generated" / "roots.ptx"

def rootsArt : Artifact := ⟨"_ZN6sigaba4mp1212roots_kernelEPNS0_3KeyE", RootsText.toUTF8⟩

certify_ptx roots from RootsText entry "_ZN6sigaba4mp1212roots_kernelEPNS0_3KeyE" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
