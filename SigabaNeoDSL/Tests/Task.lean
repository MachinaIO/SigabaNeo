import SigabaNeoDSL.Tests.Example
import SigabaNeoDSL.Tests.RandomOracle
import SigabaNeoDSL.Tests.ToyLWE

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

def shapeRate (θ : ℕ) := if θ = 0 then growth(2 ^ κ) else growth(2 ^ (2 * κ))

sigaba problem Task : Example where
  Msg := ?
  implementation := ?
  assumptions
    A (θ : ℕ) := ToyLWE
      k := θ
      m := κ + 1
      q := 0
      strength shapeRate θ
    B := ToyLWE
      m := κ + 1
      k := κ
      q := 0
      strength growth(2 ^ κ)
  oracles
    Long := RandomOracle
      ℓ := fun κ => κ + 1
    Short := RandomOracle
      ℓ := fun _ => 1

example (θ : ℕ) : Task.strength.A θ = shapeRate θ := rfl
example (θ : ℕ) : (Task.assumptions 0).H θ = Task.strength.A θ := rfl
example (θ n : ℕ) : (Task.assumptions 0).problem θ n = (ToyLWE (n+1) θ 0).problem := rfl

end SigabaNeo.DSL.Tests
