import SigabaNeoDSL.Tests.Submission.Fast

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

/-- An empty body has a certified zero NAND count. -/
sigaba submission Immediate : Fast where
  implementation := idleCircuit
  costs
    Echo := 0
  Simple assumes nothing
  Other assumes nothing
  proof
    costs
      Echo := .of_forall fun _ ↦ rfl
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
