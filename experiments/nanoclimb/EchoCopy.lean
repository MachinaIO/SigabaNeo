import SigabaNeoStd.Circuit.Direct.Compiler.Program
import SigabaNeoStd.Circuit.Asymptotic
import ExampleProject.Fixed

namespace ExampleProject

open SigabaNeo SigabaNeo.Circuit.Direct

/-- Both inputs of this eight-bit selector carry the same value. Each repeat uses 32 NANDs. -/
def echoBody : Circuit.Node :=
  .loop "i" (.add .kappa 1) (.select { buf := "y" } { buf := "s" } { buf := "x" } { buf := "x" })

def echoCopy : Circuit.Implementation where
  name := "Repeated selection"
  buffers := [⟨"x",1,8⟩,⟨"y",1,8⟩,⟨"s",1,1⟩]
  algorithms := [⟨"Echo",["x"],["y"],echoBody⟩]

sigaba submission EchoCopy : Fixed where
  implementation := echoCopy
  circuits := Compiler.standard
  Simple assumes nothing
  Other assumes nothing
  proof
    realized := Compiler.standard_correct echoCopy (by
      simp [Compiler.SupportedProgram, Compiler.Subprograms, echoCopy, echoBody, Compiler.Supported])
      (by decide)
    Simple := fun _ _ _ _ _ ↦ trivial
    Other := fun _ _ _ _ _ ↦ trivial

/-- The score follows the submitted physical network for the whole family. -/
theorem EchoCopy.nandCosts :
    EchoCopy.data.HasNandCosts [("Echo", (Size.kappa + 1) * 32)] := by
  intro row hr
  obtain rfl := List.mem_singleton.mp hr
  exact Filter.Eventually.of_forall fun k ↦ ⟨rfl, rfl⟩

end ExampleProject
