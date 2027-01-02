import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-! Checked decoding of the runtime `decision_first` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def DecisionFirstText : String :=
  ptx_entry "_ZN6sigaba4mp1215decision_kernelILb1EEEvNS0_5ShapeEPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj" from mp12_source

def decision_firstArt : Artifact :=
  ⟨"_ZN6sigaba4mp1215decision_kernelILb1EEEvNS0_5ShapeEPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj",
    DecisionFirstText.toUTF8⟩

certify_ptx decision_first from DecisionFirstText
  entry "_ZN6sigaba4mp1215decision_kernelILb1EEEvNS0_5ShapeEPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj"
  stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
