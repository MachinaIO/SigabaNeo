import AssumptionLedger.Tests.RingLWEEcho
import AssumptionLedger.Tests.EchoGraph

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL

sigaba submission RingLWEOverclaiming : RingLWEEcho where
  implementation := ledgerEchoGraph
  Simple assumes nothing
  Other assumes RLWE (shape := standardRingSchedule) at size κ with growth(2 ^ (2 * κ))
  proof
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end AssumptionLedger.Tests
