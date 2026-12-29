import AssumptionLedger.Tests.RingLWEEcho
import AssumptionLedger.Tests.Regimes
import AssumptionLedger.Tests.EchoCircuit

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL

sigaba submission RingLWEOverclaiming : RingLWEEcho where
  implementation := ledgerEchoCircuit
  Simple assumes nothing
  Other assumes RingLWE (regime := standardRingRegime) with growth(2 ^ (2 * κ))
  proof
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end AssumptionLedger.Tests
