import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `uniform` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def UniformText : String :=
  ptx_entry "_ZN6sigaba4mp1214uniform_kernelENS0_5ShapeENS0_5TowerEPNS0_3KeyEPKmPm" from mp12_source

def uniformArt : Artifact :=
  ⟨"_ZN6sigaba4mp1214uniform_kernelENS0_5ShapeENS0_5TowerEPNS0_3KeyEPKmPm",
    UniformText.toUTF8⟩

certify_ptx uniform from UniformText
  entry "_ZN6sigaba4mp1214uniform_kernelENS0_5ShapeENS0_5TowerEPNS0_3KeyEPKmPm"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
