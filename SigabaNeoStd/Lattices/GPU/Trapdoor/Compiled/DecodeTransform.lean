import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `transform` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def TransformText : String :=
  ptx_entry "_ZN6sigaba4mp1216transform_kernelENS0_11RawNttBatchEjmb" from mp12_source

def transformArt : Artifact :=
  ⟨"_ZN6sigaba4mp1216transform_kernelENS0_11RawNttBatchEjmb",
    TransformText.toUTF8⟩

certify_ptx transform from TransformText
  entry "_ZN6sigaba4mp1216transform_kernelENS0_11RawNttBatchEjmb"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
