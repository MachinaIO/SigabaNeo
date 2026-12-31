import SigabaNeoDSL.Tests.InModel

/-! Regression tests for statistical and computational properties in the same oracle. -/

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- error: oracle properties do not support SearchHard -/
#guard_msgs in
sigaba oracle OracleDecision where
  slots
    t : Size .bound

  public algorithms
    Read (x : Bits) → (y : Bits)
  cost
    Read := |x|
  game Event :=
    return true
  property Unsupported := SearchHard Event at t

end SigabaNeo.DSL.Tests
