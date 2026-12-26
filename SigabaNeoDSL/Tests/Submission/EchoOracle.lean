import SigabaNeoDSL.Tests.Examples

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

sigaba oracle EchoOracle where
  public algorithms
    Copy (x : Bits) → (answer : Bits)
  cost
    Copy := 0

end SigabaNeo.Tests.Submission
