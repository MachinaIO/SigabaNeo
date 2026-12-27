import AssumptionLedger.Tests.LedgerEcho
import AssumptionLedger.Tests.Regimes

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices

sigaba problem FixedRegimeRingLWEEcho : LedgerEcho where
  Other.t := growth(2 ^ (κ ^ (1 / 3)))
  implementation := ?
  assumptions
    RingLWE (regime := standardRingRegime)

end AssumptionLedger.Tests
