import SigabaNeoDSL.Tests.Submission.Fast

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

/-- A submission is a circuit; it declares no cost. -/
sigaba submission Immediate : Fast where
  implementation := idleCircuit
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
