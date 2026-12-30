import ExampleProject.Fixed
import ExampleProject.Lemmas

namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba submission EchoIdentity : Fixed where
  implementation := idleCircuit
  costs
    Echo := 0
  Simple assumes nothing
  Other assumes nothing
  proof
    costs
      Echo := .of_forall fun _ ↦ rfl
    Simple := fun _ _ _ _ _ ↦ simple
    Other := fun _ _ _ _ _ ↦ trivial

end ExampleProject
