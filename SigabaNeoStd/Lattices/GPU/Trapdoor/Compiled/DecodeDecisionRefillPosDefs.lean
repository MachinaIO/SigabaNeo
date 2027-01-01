import SigabaNeoStd.GPU.PTX.DecodeCallsGen

/-! For a positive shift, the refill entry realigns the saved accumulator before comparison. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def DecisionRefillPosText : String := include_str ".." / "cuda" / "generated" / "profiles" / "3-31" / "decision_refill.ptx"

def decision_refill_posArt : Artifact := ⟨"_ZN6sigaba4mp1215decision_kernelILb0EEEvPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj", DecisionRefillPosText.toUTF8⟩

certify_ptx_calls decision_refill_pos from DecisionRefillPosText entry "_ZN6sigaba4mp1215decision_kernelILb0EEEvPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj" stage "defs" 4

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
