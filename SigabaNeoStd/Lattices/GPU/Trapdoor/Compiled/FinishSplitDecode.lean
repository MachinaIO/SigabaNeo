import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the two-prime finish entry from mp12.cu

The text is the `finish_kernel` entry compiled with `-DSIGABA_MP12_BASE=256
-DSIGABA_MP12_DIGITS=4`, where the correction is recovered from two residues.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def FinishSplitText : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "256-4" / "finish.ptx"

def finish_splitArt : Artifact :=
  ⟨"_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE", FinishSplitText.toUTF8⟩

certify_ptx finish_split from FinishSplitText entry "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
