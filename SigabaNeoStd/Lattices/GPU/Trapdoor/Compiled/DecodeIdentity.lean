import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `identity` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def IdentityText : String :=
  ptx_entry "_ZN6sigaba4mp1215identity_kernelENS0_5ShapeEPj" from mp12_source

def identityArt : Artifact :=
  ⟨"_ZN6sigaba4mp1215identity_kernelENS0_5ShapeEPj",
    IdentityText.toUTF8⟩

certify_ptx identity from IdentityText
  entry "_ZN6sigaba4mp1215identity_kernelENS0_5ShapeEPj"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
