import SigabaNeoDSL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Loop

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- A programmable random oracle with a shared table. -/
sigaba oracle RandomOracle where
  slots
    ℓ : ℕ → ℕ

  state
    T : Bits ⇀ BitVec (ℓ κ) := ∅

  public algorithm Hash (x : Bits) :=
    match T x with
    | some y => y
    | none =>
      y ← $ BitVec (ℓ κ)
      T x := y
      y

  private algorithm Program (x : Bits, y : BitVec (ℓ κ)) :=
    if (T x).isSome then false
    else T x := y; true

#sigaba_show RandomOracle

example (ℓ : ℕ → ℕ) : (RandomOracle ℓ).ops = 2 := rfl

end SigabaNeo.DSL.Tests
