import SigabaNeoDSL.Tests.Submission.AnyProduct
import SigabaNeoStd.Circuit.Examples.PolyMul

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests
open SigabaNeo.Circuit.Examples.PolyMul

sigaba submission Transform : AnyProduct where
  implementation := ntt
  Trivial assumes nothing
  proof
    Trivial := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
