import SigabaNeoStd.Circuit.PowerOfTwo.DirectNoise
import SigabaNeoStd.Circuit.Direct.Compiler.Program
import SigabaNeoStd.Lattices.PKE.Regev.Circuit
import SigabaNeoStd.Lattices.PKE.Regev.DirectMatrix

/-! All three algorithms, including each random oracle boundary, are
covered by the same structural compiler as the noninteractive examples. -/
namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo
open Circuit Circuit.Direct Circuit.Direct.Compiler

private theorem cbd : HasKernel CBD 3 := by
  intro args ha
  match args,ha with
  | [m,w,t],_ => exact certified_cbd m w t

private theorem matrix : HasKernel MatVec 3 := by
  intro args ha
  match args,ha with
  | [m,n,w],_ => exact certified_matVec m n w

private theorem transposeMatrix : HasKernel TMatVec 3 := by
  intro args ha
  match args,ha with
  | [m,n,w],_ => exact certified_tMatVec m n w

private theorem innerProduct : HasKernel MaskDot 2 := by
  intro args ha
  match args,ha with
  | [m,w],_ => exact certified_maskDot m w

private theorem decode : HasKernel Decrypt 2 := by
  intro args ha
  match args,ha with
  | [n,w],_ => exact certified_decrypt n w

set_option maxHeartbeats 800000 in
theorem supported : SupportedProgram regev := by
  simp only [SupportedProgram,Subprograms,regev,regevRaw,List.map_cons,List.map_nil,
    nameOracle,nameOracleAll,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,Supported,SupportedList,and_true,List.length_cons,List.length_nil,Nat.reduceAdd,
    kernel_uniform,kernel_pack,kernel_unpack,kernel_frame,cbd,matrix,transposeMatrix,
    innerProduct,decode]
  exact fun _ h => h.elim

theorem wired : wiredProgram regev = true := by decide

end SigabaNeo.Lattices.PKE.Regev
