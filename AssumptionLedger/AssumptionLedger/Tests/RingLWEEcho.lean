import AssumptionLedger.Tests.LedgerEcho
import AssumptionLedger.Tests.Schedules

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices SigabaNeo.Lattices.Schedules

sigaba problem RingLWEEcho : LedgerEcho where
  Other.t := growth(2 ^ (κ ^ (1 / 3)))
  implementation := ?
  assumptions
    RLWE (θ : RingLWESchedule) := RingLWE
      p := θ.params κ

end AssumptionLedger.Tests
