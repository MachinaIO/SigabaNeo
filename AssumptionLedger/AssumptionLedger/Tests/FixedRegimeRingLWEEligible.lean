import AssumptionLedger.Tests.FixedRegimeRingLWEEcho
import AssumptionLedger.Tests.EchoCircuit

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL

sigaba submission FixedRegimeRingLWEEligible : FixedRegimeRingLWEEcho where
  implementation := ledgerEchoCircuit
  costs
    Echo := 0
  Simple assumes nothing
  Other assumes RingLWE with growth(2 ^ (κ ^ (1 / 3)))
  proof
    costs
      Echo := .of_forall fun _ ↦ rfl
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end AssumptionLedger.Tests
