import ExampleProject.Spec
import ExampleProject.Lemmas

namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba submission result : Fixed where
  implementation := idleGraph
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ _ ↦ simple
    Other := fun _ _ _ _ _ ↦ trivial

end ExampleProject
