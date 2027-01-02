import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `roots` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def RootsText : String :=
  ptx_entry "_ZN6sigaba4mp1212roots_kernelENS0_5ShapeEPNS0_3KeyENS0_7ModulusEj" from mp12_source

def rootsArt : Artifact :=
  ⟨"_ZN6sigaba4mp1212roots_kernelENS0_5ShapeEPNS0_3KeyENS0_7ModulusEj",
    RootsText.toUTF8⟩

certify_ptx roots from RootsText
  entry "_ZN6sigaba4mp1212roots_kernelENS0_5ShapeEPNS0_3KeyENS0_7ModulusEj"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
