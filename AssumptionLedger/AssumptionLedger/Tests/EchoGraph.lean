import SigabaNeoDSL

/-!
# Shared implementation graph for `AssumptionLedger.Tests` submissions
-/

namespace AssumptionLedger.Tests

open SigabaNeo.Graph

def ledgerEchoGraph : Implementation where
  name := "ledgerEcho"
  buffers := [⟨"out", 1, .const 1⟩]
  algorithms := [{ name := "Echo", inputs := [], outputs := ["out"], body := .seq [] }]

end AssumptionLedger.Tests
