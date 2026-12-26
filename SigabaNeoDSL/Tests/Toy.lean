import SigabaNeoDSL

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-! ### Problems declare a vocabulary -/

sigaba primitive Toy where
  types
    K
  given (unary κ)
  vocabulary 1
  algorithms
    Gen () → (k : K) randomized

example (K : ℕ → Type) [∀ κ, HasBits (K κ)] : (Toy K []).vocabulary = 1 := rfl

end SigabaNeo.DSL.Tests
