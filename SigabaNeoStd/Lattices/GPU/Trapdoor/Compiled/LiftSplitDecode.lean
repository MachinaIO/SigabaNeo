import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the two-component lift entry from mp12.cu

The text is the `lift_kernel` entry compiled with `-DSIGABA_MP12_BASE=256
-DSIGABA_MP12_DIGITS=4`, where every proposal coordinate is split.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def LiftSplitText : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "256-4" / "lift.ptx"

def lift_splitArt : Artifact :=
  ⟨"_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE", LiftSplitText.toUTF8⟩

certify_ptx lift_split from LiftSplitText entry "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
