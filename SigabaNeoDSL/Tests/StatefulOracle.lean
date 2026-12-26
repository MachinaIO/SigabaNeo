import SigabaNeoDSL.Tests.StatefulOracle.Registers
import SigabaNeoDSL.Tests.StatefulOracle.Copy

/-! Regression tests for direct oracle definitions. -/

namespace SigabaNeo.DSL.Tests.StatefulOracle

open SigabaNeo SigabaNeo.DSL Cslib

/-- error: a stateful oracle needs a body for every algorithm -/
#guard_msgs in
sigaba oracle StatefulOracle where
  public algorithms
    Foo (x : Bits) → (y : Bits)
  private algorithm Bar (x : Bits) := x

/-- error: duplicate oracle state variable -/
#guard_msgs in
sigaba oracle StatefulOracle where
  state
    k : Bool := false
    k : Bool := true
  public algorithm Get () := k

/-- error: oracle state cannot shadow a setting or κ -/
#guard_msgs in
sigaba oracle StatefulOracle where
  slots
    key : Bool
  state
    key : Bool := true
  public algorithm Get () := key

/-- error: cannot shadow oracle state 'k' -/
#guard_msgs in
sigaba oracle StatefulOracle where
  state
    k : Bool := false
  public algorithm Read (k : Bool) := k

/-- error: not an oracle state variable -/
#guard_msgs in
sigaba oracle StatefulOracle where
  public algorithm Set (x : Bool) := y := x; true

/-- error: every algorithm needs a cost -/
#guard_msgs in
sigaba oracle StatefulOracle where
  public algorithm Read () := true
  private algorithm Write () := true
  cost
    Read := 1

end SigabaNeo.DSL.Tests.StatefulOracle
