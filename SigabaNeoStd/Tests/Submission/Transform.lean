import SigabaNeoDSL.Tests.Submission.AnyProduct
import SigabaNeoStd.Circuit.Examples.PolyMulDirect

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests
open SigabaNeo.Circuit.Examples.PolyMul
open SigabaNeo.Circuit.Direct

sigaba submission Transform : AnyProduct where
  implementation := ntt
  controllers := fun k a => (Compiler.driver (coinValue 0) ntt k (AnyProduct.sig a).name).controller
  Trivial assumes nothing
  proof
    realized := fun k a => Compiler.driver_correct ntt ntt_supported k (AnyProduct.sig a).name
    Trivial := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
