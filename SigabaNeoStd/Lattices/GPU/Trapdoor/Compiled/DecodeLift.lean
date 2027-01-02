import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `lift` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def LiftText : String :=
  ptx_entry "_ZN6sigaba4mp1211lift_kernelENS0_5ShapeEPKNS0_8ProposalEPNS0_4WorkE" from mp12_source

def liftArt : Artifact :=
  ⟨"_ZN6sigaba4mp1211lift_kernelENS0_5ShapeEPKNS0_8ProposalEPNS0_4WorkE",
    LiftText.toUTF8⟩

certify_ptx lift from LiftText
  entry "_ZN6sigaba4mp1211lift_kernelENS0_5ShapeEPKNS0_8ProposalEPNS0_4WorkE"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
