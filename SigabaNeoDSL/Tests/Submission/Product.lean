import SigabaNeoDSL.Tests.Examples

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

sigaba primitive Product where
  given (unary κ)
  algorithms
    Mul () → (c : Bits)
  requirement Trivial := True

end SigabaNeo.Tests.Submission
