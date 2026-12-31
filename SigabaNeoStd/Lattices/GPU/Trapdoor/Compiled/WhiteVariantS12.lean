import SigabaNeoStd.GPU.PTX.DecodeCallsGen

/-!
# The white kernel with a narrowed bucket field above the offset

A bucket of more than `2^21` points takes its offset from a second tape
word. The fixture is the extracted sm_89 entry at the first radix with
this instruction sequence. The CUDA source is shared by all radices.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def WhiteS12Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "4097-31" / "white.ptx"

def white_s12Art : Artifact := ⟨"_ZN6sigaba4mp1212white_kernelEPKmPNS0_8ProposalE", WhiteS12Text.toUTF8⟩

certify_ptx_calls white_s12 from WhiteS12Text entry "_ZN6sigaba4mp1212white_kernelEPKmPNS0_8ProposalE" stage "all" 3

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
