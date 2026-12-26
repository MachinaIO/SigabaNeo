import SigabaNeoDSL.Tests.Examples

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

sigaba primitive Configured where
  slots
    tag : ℕ
  given (unary tag)
  algorithms
    Echo () → (out : Bits)
  requirement Good := True

end SigabaNeo.DSL.Tests
