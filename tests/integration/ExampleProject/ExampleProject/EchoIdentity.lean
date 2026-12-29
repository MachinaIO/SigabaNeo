import ExampleProject.Fixed
import ExampleProject.Lemmas

namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba submission EchoIdentity : Fixed where
  implementation := idleCircuit
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ _ ↦ simple
    Other := fun _ _ _ _ _ ↦ trivial

end ExampleProject
