import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `subtract` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def SubtractText : String :=
  ptx_entry "_ZN6sigaba4mp1215subtract_kernelENS0_5ShapeENS0_5TowerEPm" from mp12_source

def subtractArt : Artifact :=
  ⟨"_ZN6sigaba4mp1215subtract_kernelENS0_5ShapeENS0_5TowerEPm",
    SubtractText.toUTF8⟩

certify_ptx subtract from SubtractText
  entry "_ZN6sigaba4mp1215subtract_kernelENS0_5ShapeENS0_5TowerEPm"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
