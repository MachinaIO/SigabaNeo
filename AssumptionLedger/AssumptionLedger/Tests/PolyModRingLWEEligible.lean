import AssumptionLedger.Tests.PolyModRingLWEEcho
import AssumptionLedger.Tests.Regimes
import AssumptionLedger.Tests.EchoCircuit

namespace AssumptionLedger.Tests

open SigabaNeo SigabaNeo.DSL

sigaba submission PolyModRingLWEEligible : PolyModRingLWEEcho where
  implementation := ledgerEchoCircuit
  nandCosts := [("Echo", 0)]
  Simple assumes nothing
  Other assumes RingLWE (regime := polyModRingRegime) with growth(2 ^ ((1 / 16) * κ))
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

end AssumptionLedger.Tests
