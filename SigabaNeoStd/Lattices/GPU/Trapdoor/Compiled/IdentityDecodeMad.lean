import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Non-power-of-two diagonal stride in the generated identity entry
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def IdentityMadText : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "3-22" / "identity.ptx"

def identity_madArt : Artifact := ⟨"_ZN6sigaba4mp1215identity_kernelEPj", IdentityMadText.toUTF8⟩

certify_ptx identity_mad from IdentityMadText entry "_ZN6sigaba4mp1215identity_kernelEPj" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
