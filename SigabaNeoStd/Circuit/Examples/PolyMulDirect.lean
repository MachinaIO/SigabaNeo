import SigabaNeoStd.Circuit.Examples.PolyMul
import SigabaNeoStd.Circuit.Direct.Compiler.Program
import SigabaNeoStd.Circuit.Direct.Scalar

/-! The product circuits use the certified scalar kernels at every call,
including the subcircuits for the forward and inverse transforms. -/
namespace SigabaNeo.Circuit.Examples.PolyMul
open Direct Direct.Compiler

theorem schoolbook_supported : SupportedProgram schoolbook := by
  simp only [SupportedProgram,Subprograms,schoolbook,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq,IsEmpty.forall_iff,Supported,SupportedList,and_true]
  exact ⟨fun _ => trivial,Residue.mulAdd,Residue.sub⟩

theorem ntt_supported : SupportedProgram ntt := by
  simp only [SupportedProgram,Subprograms,ntt,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq,Supported,SupportedList,true_and,and_true]
  exact ⟨⟨Residue.gs,Residue.ct⟩,Residue.mul,Residue.mul,Residue.mul,Residue.mul⟩

end SigabaNeo.Circuit.Examples.PolyMul
