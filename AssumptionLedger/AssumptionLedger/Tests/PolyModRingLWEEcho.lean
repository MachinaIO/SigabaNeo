import AssumptionLedger.Tests.LedgerEcho
import SigabaNeoStd.Lattices.Regimes

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices

sigaba problem PolyModRingLWEEcho : LedgerEcho where
  Other.t := growth(2 ^ ((1 / 16) * κ))
  implementation := ?
  assumptions
    RingLWE where (·.PolyModulus)

end AssumptionLedger.Tests
