import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Compiler variants of the unsigned and signed digit windows in init_digits_kernel

Each fixture is the extracted sm_89 entry at the first scale with that
instruction sequence. The CUDA source is shared by all scales.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def InitDigitsS1Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "3-31" / "init_digits.ptx"

def init_digits_s1Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS1Text.toUTF8⟩

certify_ptx init_digits_s1 from InitDigitsS1Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

def InitDigitsS8Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "257-31" / "init_digits.ptx"

def init_digits_s8Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS8Text.toUTF8⟩

certify_ptx init_digits_s8 from InitDigitsS8Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

def InitDigitsS9Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "513-31" / "init_digits.ptx"

def init_digits_s9Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS9Text.toUTF8⟩

certify_ptx init_digits_s9 from InitDigitsS9Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

def InitDigitsS10Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "1025-31" / "init_digits.ptx"

def init_digits_s10Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS10Text.toUTF8⟩

certify_ptx init_digits_s10 from InitDigitsS10Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

def InitDigitsS16Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "65537-31" / "init_digits.ptx"

def init_digits_s16Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS16Text.toUTF8⟩

certify_ptx init_digits_s16 from InitDigitsS16Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

def InitDigitsS17Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "131073-31" / "init_digits.ptx"

def init_digits_s17Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS17Text.toUTF8⟩

certify_ptx init_digits_s17 from InitDigitsS17Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

def InitDigitsS24Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "16777217-31" / "init_digits.ptx"

def init_digits_s24Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS24Text.toUTF8⟩

certify_ptx init_digits_s24 from InitDigitsS24Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

def InitDigitsS25Text : String :=
  include_str ".." / "cuda" / "generated" / "profiles" / "33554433-31" / "init_digits.ptx"

def init_digits_s25Art : Artifact := ⟨"_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE", InitDigitsS25Text.toUTF8⟩

certify_ptx init_digits_s25 from InitDigitsS25Text entry "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
