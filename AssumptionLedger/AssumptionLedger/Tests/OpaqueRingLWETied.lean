import AssumptionLedger.Tests.RingLWEEcho
import AssumptionLedger.Tests.Regimes
import AssumptionLedger.Tests.EchoCircuit

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL

sigaba submission OpaqueRingLWETied : RingLWEEcho where
  implementation := ledgerEchoCircuit
  costs
    Echo := 0
  Simple assumes nothing
  Other assumes RingLWE (regime := opaqueScaleRegime) with growth(2 ^ (κ ^ (1 / 2) * log κ))
  proof
    costs
      Echo := .of_forall fun _ ↦ rfl
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end AssumptionLedger.Tests
