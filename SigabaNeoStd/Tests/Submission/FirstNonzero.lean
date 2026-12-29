import SigabaNeoDSL.Tests.Submission.Fast
import SigabaNeoStd.Circuit.Direct.Compiler.Program

/-! End-to-end test of a bounded scan with secret indices. The first
nonzero row is returned. A bad address only rejects a live iteration. -/
namespace SigabaNeo.Tests.Submission
open SigabaNeo.DSL.Tests Circuit Direct

def firstNonzero : Implementation where
  name := "first nonzero row"
  buffers := [⟨"a",3,2⟩,⟨"indices",.kappa,2⟩,⟨"y",1,2⟩]
  subcircuits := [⟨"scan",["n"],["table","addr","out"],
    .until "j" "n" {buf := "out"}
      (.gather {buf := "out"} "table" {buf := "addr",idx := {terms := [("j",1)]}})⟩]
  algorithms := [⟨"Echo",["a","indices"],["y"],.invoke "scan" [.kappa] ["a","indices","y"]⟩]

theorem firstNonzero_supported : Compiler.SupportedProgram firstNonzero := by
  simp [Compiler.SupportedProgram,Compiler.Subprograms,firstNonzero,Compiler.Supported]

sigaba submission FirstNonzero : Fast where
  implementation := firstNonzero
  circuits := Compiler.standard
  Simple assumes nothing
  Other assumes nothing
  proof
    realized := Compiler.standard_correct firstNonzero firstNonzero_supported (by decide)
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
