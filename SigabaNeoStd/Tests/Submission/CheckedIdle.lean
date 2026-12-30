import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoDSL.Tests.Submission.Fast
namespace SigabaNeo.Tests.Submission
open SigabaNeo.DSL.Tests Circuit Direct

/-- An always-true acceptance flag built from one NAND on zero inputs.
The program is identical to Immediate. Only its submitted circuit changes. -/
def checkedIdle : Family := fun _ _ _ => .one
  (.logic (fun _ => 0) (fun _ => 0) [] [] [] [] 0
    ⟨.wires (literal 0), some .nand⟩)

theorem checked_ok (k : Nat) (name : String) :
    (checkedIdle idleCircuit k name).Implements (ops := 0) ⟨idleCircuit,name,k⟩ := by
  funext x
  simp only [Plan.interact,Program.runOracle]
  cases ha : idleCircuit.algorithm? name with
  | none => rfl
  | some a =>
    have h := List.mem_of_find?_eq_some ha
    simp only [idleCircuit,List.mem_singleton] at h
    subst a
    simp only [Plan.run,Implementation.run,ha]
    rfl

sigaba submission CheckedIdle : Fast where
  implementation := idleCircuit
  circuits := checkedIdle
  Simple assumes nothing
  Other assumes nothing
  proof
    realized := checked_ok
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

theorem CheckedIdle.nandCosts :
    CheckedIdle.data.HasNandCosts [("Echo", 1)] := by
  intro row hr
  obtain rfl := List.mem_singleton.mp hr
  exact Filter.Eventually.of_forall fun _ ↦ ⟨rfl, rfl⟩

end SigabaNeo.Tests.Submission
