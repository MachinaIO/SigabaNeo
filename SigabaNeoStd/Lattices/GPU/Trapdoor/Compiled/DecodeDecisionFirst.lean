import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the decision_first entry with a uniform plane loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 48000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 60000000
attribute [local cbv_eval] commasStep

def DecisionFirstText : String := include_str ".." / "cuda" / "generated" / "decision_first.ptx"

def decision_firstArt : Artifact := ⟨"_ZN6sigaba4mp1215decision_kernelILb1EEEvPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj", DecisionFirstText.toUTF8⟩

certify_ptx decision_first from DecisionFirstText entry "_ZN6sigaba4mp1215decision_kernelILb1EEEvPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
