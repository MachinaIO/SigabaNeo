import SigabaNeoStd.Circuit.Asymptotic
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

open Compiler in
theorem FirstNonzero.work (k : Nat) : (FirstNonzero.data.network k "Echo").work = 104 * k := by
  let idx : Ref := {buf := "indices",idx := {terms := [("j",1)]}}
  let read := Node.gather {buf := "y"} "a" idx
  change ((emit firstNonzero k library (.until "j" .kappa {buf := "y"} read)).make
    (firstNonzero.sizeEnv k)).work = _
  rw [until_work]
  have cost (e : WiringEnv) : ((emit firstNonzero k library read).make e).work = 87 := by
    change (Template.lookup e {buf := "y"} "a" idx 3 2 2 2).work = _
    rfl
  have stop (e : WiringEnv) : (advance firstNonzero k {buf := "y"} (writes read) e).work = 17 := by rfl
  simp [cost,stop,Size.eval,Nat.mul_comm]

theorem FirstNonzero.nandCosts :
    FirstNonzero.data.HasNandCosts [("Echo", 104 * Size.kappa)] := by
  intro row hr
  obtain rfl := List.mem_singleton.mp hr
  exact Filter.Eventually.of_forall fun k ↦ ⟨rfl, FirstNonzero.work k⟩

end SigabaNeo.Tests.Submission
