import SigabaNeoDSL

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- Search LWE without error (illustration). -/
sigaba assumption ToySearch where
  slots
    m : ℕ
    k : ℕ
    q : ℕ
  search :=
    A ← $ Matrix (Fin m) (Fin k) (ZMod (q+2))
    s ← $ (Fin k → ZMod (q+2))
    send (A, A.mulVec s)
    w ← receive
    return w = s

end SigabaNeo.DSL.Tests
