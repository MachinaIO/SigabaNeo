import PE.ExpLUT.Circuit
import SigabaNeoStd.Circuit.Direct.Compiler.Program
import SigabaNeoStd.Circuit.RingOps.Direct.Automorphism
import SigabaNeoStd.Circuit.RingOps.Direct.Gaussian
import SigabaNeoStd.Circuit.RingOps.Direct.Magnitude
import SigabaNeoStd.Circuit.RingOps.Direct.Digits
import SigabaNeoStd.Circuit.RingOps.Direct.Lookup
import SigabaNeoStd.Circuit.RingOps.Direct.Monomial
import SigabaNeoStd.Circuit.RingOps.Direct.Samplers
import SigabaNeoStd.Circuit.RingOps.Direct.Scale
import PE.ExpLUT.Direct.TableParse

/-! Every call in all six subcircuits and five algorithms has a direct NAND implementation. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND

open SigabaNeo.Circuit.Direct.Kernels
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem supported (s : Nat) : SupportedProgram (explutCircuit s) := by
  simp only [SupportedProgram,Subprograms,explutCircuit,explutRaw,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq,Supported,SupportedList,and_true,List.length_cons,
    List.length_nil,Nat.reduceAdd,kernel_Aut,kernel_GInvT,kernel_MatMulT,kernel_RAdd,kernel_RSub,kernel_ScaleG,
    kernel_LutCoefs,kernel_const,kernel_SampleU,kernel_SampleCBD,kernel_SampleBit,kernel_SampleGaussian,
    kernel_SampleFlood,kernel_frame,kernel_pack,kernel_unpack,kernel_Field,kernel_TableParse,
    kernel_EncBit,kernel_GDec,kernel_Decode,kernel_Mask,kernel_MonoMul,
    kernel_RotBlocks,kernel_VecMat]

set_option maxRecDepth 100000 in
/-- No truncation or width comparison is hidden in the public wiring. -/
theorem wired : Compiler.wiredProgram explut = true := by decide +kernel

end AdvancedCryptography.ExpLUT.Arch.NAND
