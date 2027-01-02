import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `public_lift` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def PublicLiftText : String :=
  ptx_entry "_ZN6sigaba4mp1218public_lift_kernelENS0_5ShapeEPKNS0_8ProposalEPmm" from mp12_source

def public_liftArt : Artifact :=
  ⟨"_ZN6sigaba4mp1218public_lift_kernelENS0_5ShapeEPKNS0_8ProposalEPmm",
    PublicLiftText.toUTF8⟩

certify_ptx public_lift from PublicLiftText
  entry "_ZN6sigaba4mp1218public_lift_kernelENS0_5ShapeEPKNS0_8ProposalEPmm"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
