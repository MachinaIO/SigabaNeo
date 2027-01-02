import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `norm` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def NormText : String :=
  ptx_entry "_ZN6sigaba4mp1211norm_kernelENS0_5ShapeEPNS0_3KeyE" from mp12_source

def normArt : Artifact :=
  ⟨"_ZN6sigaba4mp1211norm_kernelENS0_5ShapeEPNS0_3KeyE",
    NormText.toUTF8⟩

certify_ptx norm from NormText
  entry "_ZN6sigaba4mp1211norm_kernelENS0_5ShapeEPNS0_3KeyE"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
