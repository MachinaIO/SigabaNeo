import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeGen

/-!
# Checked decoding of the raw_matrix_mul entry from mp12.cu
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def RawMatrixMulText : String :=
  ptx_entry "_ZN6sigaba4mp1221raw_matrix_mul_kernelENS0_10RawLimbSetES1_S1_S1_mmmmmmbbNS0_14RawReciprocalsE" from mp12_source

def raw_matrix_mulArt : Artifact := ⟨"_ZN6sigaba4mp1221raw_matrix_mul_kernelENS0_10RawLimbSetES1_S1_S1_mmmmmmbbNS0_14RawReciprocalsE", RawMatrixMulText.toUTF8⟩

certify_ptx raw_matrix_mul from RawMatrixMulText entry "_ZN6sigaba4mp1221raw_matrix_mul_kernelENS0_10RawLimbSetES1_S1_S1_mmmmmmbbNS0_14RawReciprocalsE" stage "all" 1 native_args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
