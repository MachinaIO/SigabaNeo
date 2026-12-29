import SigabaNeoDSL

/-!
# Shared implementation circuit for `AssumptionLedger.Tests` submissions
-/

namespace AssumptionLedger.Tests

open SigabaNeo.Circuit

def ledgerEchoCircuit : Implementation where
  name := "ledgerEcho"
  buffers := [⟨"out", 1, .const 1⟩]
  algorithms := [{ name := "Echo", inputs := [], outputs := ["out"], body := .seq [] }]

end AssumptionLedger.Tests
