import SigabaNeoDSL.Tests.Examples

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

-- A setting of type `ℕ → Type` takes the whole schedule. Type slots under `types`
-- still take an expression indexed by `κ`.
sigaba primitive Sized where
  slots
    tag : ℕ
    payload : ℕ → Type
  given (unary tag)
  algorithms
    Echo () → (word : Bits)
  requirement Good := Nonempty (payload tag)

end SigabaNeo.Tests.Submission
