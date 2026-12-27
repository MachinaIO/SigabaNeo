import AssumptionLedger.Tests.LedgerEcho
import SigabaNeoStd.Lattices.Regimes

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices

sigaba problem RingLWEEcho : LedgerEcho where
  Other.t := growth(2 ^ (κ ^ (1 / 3)))
  implementation := ?
  assumptions
    RingLWE

end AssumptionLedger.Tests
