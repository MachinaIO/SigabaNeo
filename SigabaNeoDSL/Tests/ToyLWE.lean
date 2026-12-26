import SigabaNeoDSL

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-! ### Assumptions -/

/-- Decision LWE (illustration). -/
sigaba assumption ToyLWE where
  slots
    m : ℕ
    k : ℕ
    q : ℕ
  decision (isReal : Bool) :=
    A ← $ Matrix (Fin m) (Fin k) (ZMod (q+2))
    s ← $ (Fin k → ZMod (q+2))
    u ← $ (Fin m → ZMod (q+2))
    send (A, if isReal then A.mulVec s else u)

end SigabaNeo.DSL.Tests
