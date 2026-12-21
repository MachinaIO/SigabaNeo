import SigabaNeoDSL

/-! Regression tests for statistical and computational properties in the same oracle. -/

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

sigaba oracle KeyedHash (δ : ℝ) (t : Growth) where
  public algorithms
    Eval (k : BitVec κ, x : Bits) → (y : BitVec κ)
  cost
    Eval := κ + |x|

  game HiddenKey (real : Bool) :=
    k ← $ BitVec κ
    oracle F (x : Bits) memo := if real then Eval k x else uniform (BitVec κ)

  property Statistical := Adv[HiddenKey] ≤ δ
  property Pseudorandom := DecisionHard HiddenKey at t
  property Expanded := cost ≳ t · Adv[HiddenKey]²

private noncomputable def hiddenKey (κ : ℕ) (real : Bool) : Prog Unit :=
  Prog.draw (uniform (BitVec κ)) fun k ↦
    Prog.oracle true (Body.args fun x : Bits ↦
      if real then Answerable.answer (Call.oracle 0 (bits (k, x)) : Call (BitVec κ))
      else Answerable.answer (uniform (BitVec κ))) (.done ())

-- The statistical property still sees all strategies. Both spellings of the decision
-- property use machines with just the message channel and F, for this same implementation.
example (δ : ℝ) (t : Growth) (I : ℕ → OracleImpl 1) :
    (KeyedHash δ t).Holds I =
      let input := fun κ ↦ bits (unary κ)
      let ext := fun κ ↦ Ext.ofImpl 1 ![true] (I κ)
      let hard := DecisionHard 2 (fun _ _ ↦ 0) hiddenKey input ext t
      (∀ κ, AdvLeAll 2 (hiddenKey κ) (input κ) (ext κ) δ) ∧ hard ∧ hard := rfl

-- A problem can pass its own target to the oracle before the submission is instantiated.
sigaba primitive Consumer where
  given (unary κ)
  algorithms
    Invoke (x : Bits) → (y : Bits)
  game WrongLength :=
    (x : Bits) ← receive
    y ← Invoke x
    return y.length ≠ κ
  requirement FixedLength := Pr[WrongLength] ≤ 0

sigaba problem InModel (t : Growth) : Consumer where
  implementation := ?
  cost Invoke := ?
  assumptions := ? ⊆ []
  oracles := ? ⊆ [KeyedHash 1 t]

sigaba submission ViaOracle (t : Growth) (impl : ℕ → Impl Consumer.sig 1) : InModel t where
  implementation := impl
  cost
    Invoke := growth(κ ^ 2)
  oracles := [KeyedHash 1 t]
  FixedLength assumes nothing

example (t : Growth) (impl : ℕ → Impl Consumer.sig 1) :
    (ViaOracle t impl).oracle = Oracle.join [KeyedHash 1 t] := rfl

/-- error: oracle properties do not support SearchHard -/
#guard_msgs in
sigaba oracle BadSearch (t : Growth) where
  public algorithms
    Read (x : Bits) → (y : Bits)
  cost
    Read := |x|
  game Event :=
    return true
  property Unsupported := SearchHard Event at t

end SigabaNeo.DSL.Tests
