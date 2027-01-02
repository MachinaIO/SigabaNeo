import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `norm_v` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def NormVText : String :=
  ptx_entry "_ZN6sigaba4mp1213norm_v_kernelENS0_5ShapeEPNS0_8ProposalEPNS0_4WorkE" from mp12_source

def norm_vArt : Artifact :=
  ⟨"_ZN6sigaba4mp1213norm_v_kernelENS0_5ShapeEPNS0_8ProposalEPNS0_4WorkE",
    NormVText.toUTF8⟩

certify_ptx norm_v from NormVText
  entry "_ZN6sigaba4mp1213norm_v_kernelENS0_5ShapeEPNS0_8ProposalEPNS0_4WorkE"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
