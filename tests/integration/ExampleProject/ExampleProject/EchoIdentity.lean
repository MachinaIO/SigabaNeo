import ExampleProject.Fixed
import ExampleProject.Lemmas

namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba submission EchoIdentity : Fixed where
  implementation := idleCircuit
  nandCosts := [("Echo", 0)]
  Simple assumes nothing
  Other assumes nothing
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Simple := fun _ _ _ _ _ ↦ simple
    Other := fun _ _ _ _ _ ↦ trivial

end ExampleProject
