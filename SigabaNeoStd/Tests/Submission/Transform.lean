import SigabaNeoDSL.Tests.Submission.AnyProduct
import SigabaNeoStd.Circuit.Examples.PolyMulDirect

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests
open SigabaNeo.Circuit.Examples.PolyMul
open SigabaNeo.Circuit.Direct

sigaba submission Transform : AnyProduct where
  implementation := ntt
  circuits := Compiler.standard
  Trivial assumes nothing
  proof
    realized := Compiler.standard_correct ntt ntt_supported (by decide)
    Trivial := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
