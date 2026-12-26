import SigabaNeoDSL.Tests.Submission.AnyProduct
import SigabaNeoStd.Graph.Examples.PolyMul

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests
open SigabaNeo.Graph.Examples.PolyMul

sigaba submission Schoolbook : AnyProduct where
  implementation := schoolbook
  Trivial assumes nothing
  proof
    Trivial := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
