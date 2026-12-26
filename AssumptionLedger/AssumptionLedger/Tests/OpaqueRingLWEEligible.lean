import AssumptionLedger.Tests.RingLWEEcho
import AssumptionLedger.Tests.EchoGraph

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL

sigaba submission OpaqueRingLWEEligible : RingLWEEcho where
  implementation := ledgerEchoGraph
  Simple assumes nothing
  Other assumes RLWE (shape := opaqueScaleSchedule) at size κ with growth(2 ^ (κ ^ (1 / 3)))
  proof
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end AssumptionLedger.Tests
