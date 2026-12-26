import SigabaNeoDSL

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

-- A closed problem supplies both the statistical bound and the target by name.
sigaba primitive Consumer where
  given (unary κ)
  algorithms
    Invoke (x : Bits) → (y : Bits)
  game WrongLength :=
    (x : Bits) ← receive
    y ← Invoke x
    return y.length ≠ κ
  requirement FixedLength := Pr[WrongLength] ≤ 0

end SigabaNeo.DSL.Tests
