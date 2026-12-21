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
