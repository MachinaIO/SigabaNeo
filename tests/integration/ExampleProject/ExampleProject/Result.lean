import ExampleProject.Spec
import ExampleProject.Lemmas

namespace ExampleProject
open SigabaNeo.DSL.Tests

sigaba submission result : Fixed where
  implementation := idleImpl 0
  cost
    Echo := bounded
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ ↦ simple
    Other := fun _ _ _ _ ↦ trivial
    cost Echo := boundedCost result.data.oracle.queryCost

end ExampleProject
