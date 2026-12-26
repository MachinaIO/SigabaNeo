import SigabaNeoDSL

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- The example below checks names, shapes, initial strength, and field order. -/
sigaba primitive Example where
  types
    Msg
  given (unary κ)
  algorithms
    Echo (m : Msg) → (out : Msg) randomized
  requirement Simple := True
  requirement Other := True

end SigabaNeo.DSL.Tests
