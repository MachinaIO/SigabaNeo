import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the ntt_inverse entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def NttInverseText : String :=
  ptx_entry "_ZN6sigaba4mp1222raw_ntt_blocked_kernelILb0ELj4EjNS0_18RawNttMatrixSourceEEEvNS0_11RawNttBatchEmjjmT2_" from mp12_source

def ntt_inverseArt : Artifact := ⟨"_ZN6sigaba4mp1222raw_ntt_blocked_kernelILb0ELj4EjNS0_18RawNttMatrixSourceEEEvNS0_11RawNttBatchEmjjmT2_", NttInverseText.toUTF8⟩

certify_ptx ntt_inverse from NttInverseText entry "_ZN6sigaba4mp1222raw_ntt_blocked_kernelILb0ELj4EjNS0_18RawNttMatrixSourceEEEvNS0_11RawNttBatchEmjjmT2_" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
