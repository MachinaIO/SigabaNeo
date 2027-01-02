import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeCallsGen

/-! Checked decoding of the runtime `decision_refill` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def DecisionRefillText : String :=
  ptx_entry "_ZN6sigaba4mp1215decision_kernelILb0EEEvNS0_5ShapeEPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj" from mp12_source

def decision_refillArt : Artifact :=
  ⟨"_ZN6sigaba4mp1215decision_kernelILb0EEEvNS0_5ShapeEPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj",
    DecisionRefillText.toUTF8⟩

certify_ptx_calls decision_refill from DecisionRefillText
  entry "_ZN6sigaba4mp1215decision_kernelILb0EEEvNS0_5ShapeEPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj"
  stage "defs" 4

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
