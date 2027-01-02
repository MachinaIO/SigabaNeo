import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `init_digits` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def InitDigitsText : String :=
  ptx_entry "_ZN6sigaba4mp1218init_digits_kernelENS0_5ShapeEPKNS0_8ProposalEPNS0_4WorkE" from mp12_source

def init_digitsArt : Artifact :=
  ⟨"_ZN6sigaba4mp1218init_digits_kernelENS0_5ShapeEPKNS0_8ProposalEPNS0_4WorkE",
    InitDigitsText.toUTF8⟩

certify_ptx init_digits from InitDigitsText
  entry "_ZN6sigaba4mp1218init_digits_kernelENS0_5ShapeEPKNS0_8ProposalEPNS0_4WorkE"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
