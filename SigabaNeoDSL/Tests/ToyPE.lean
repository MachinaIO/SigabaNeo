import SigabaNeoDSL.Tests.PredicateEncryption
import SigabaNeoDSL.Tests.SquareToyLWE

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- A problem posed with an assumption. -/
sigaba problem ToyPE : PredicateEncryption where
  Attr := Fin (κ + 1) → Bool
  Msg  := Bool
  Pred := { Desc := Fin (κ + 1), eval := fun i x => x i }
  MPK MSK SK CT := ?
  implementation := ?
  Correct.t := growth(2 ^ κ)
  Hiding.t  := growth(2 ^ κ)
  assumptions
    Square (θ : ℕ) := SquareToyLWE
      k := κ
      q := κ ^ θ
      strength growth(2 ^ (0.292 * κ))

#check ToyPE.premise.Square

end SigabaNeo.DSL.Tests
