import SigabaNeoDSL

/-!
# Self-contained echo primitive for `AssumptionLedger.Tests`
-/

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL

sigaba primitive LedgerEcho where
  given (unary κ)
  algorithms
    Echo () → (out : Bits)
  requirement Simple := True
  requirement Other (t : Size .bound) := True

end AssumptionLedger.Tests
