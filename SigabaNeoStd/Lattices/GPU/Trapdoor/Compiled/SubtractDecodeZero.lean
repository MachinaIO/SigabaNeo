import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the subtract entry for a base a multiple of the modulus

`mp12.cu` compiled with `-DSIGABA_MP12_BASE=2013265921` at one digit. The compiler folds
`base % q` into the entry, so every base in this residue class shares this code.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def SubtractZeroText : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "2013265921-1" / "subtract.ptx"

def subtract_zeroArt : Artifact := ⟨"_ZN6sigaba4mp1215subtract_kernelEPj", SubtractZeroText.toUTF8⟩

certify_ptx subtract_zero from SubtractZeroText entry "_ZN6sigaba4mp1215subtract_kernelEPj" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
