import SigabaNeoDSL

/-! Regression tests for direct oracle definitions. -/

namespace SigabaNeo.DSL.Tests.StatefulOracle

open SigabaNeo SigabaNeo.DSL Cslib

-- Initializers may depend on earlier draws. The private counter shares its state
-- with both public algorithms even though it is declared first.
sigaba oracle Registers where
  slots
    seed : ℕ

  state
    coin ← $ Bool
    copy : Bool ← PMF.pure coin
    counter : ℕ := seed
  private algorithm Tick () : ℕ :=
    counter := counter + 1
    counter
  public algorithm Read (q : Bool) : Bool × ℕ :=
    let b := if q then coin else copy
    (b, counter)
  public algorithm Write (a : Bool, b : Bool, n : ℕ) : Bool :=
    coin := a
    copy := b
    counter := n
    coin
  cost
    Tick := 1
    Write := κ
    Read := 0

  game RoundTrip :=
    (b, n) ← Read false
    m ← Tick
    (c, v) ← Read false
    return b ≠ c ∨ v ≠ n + 1 ∨ v ≠ m
  property Stable := Pr[RoundTrip] ≤ 0

example (n : ℕ) : (Registers n).isPublic = ![true, true, false] := rfl
example (n κ : ℕ) : (Registers n).cost κ (2 : Fin 3) [] = 1 := rfl

example (n κ : ℕ) : (Registers.model n κ).init =
    (uniform Bool).map fun b ↦ (b, b, n) := by
  simp [Registers.model, PMF.map, Function.comp_def]

example (n κ : ℕ) (a b : Bool) (s : Bool × Bool × ℕ) :
    (Registers.model n κ).step 1 (encodeTuple [bits a, bits b, bits n]) s =
      PMF.pure (bits a, a, b, n) := by
  simp [Registers.model, DSL.StatefulOracle.encode, PMF.pure_map]

-- Wrong number of words and invalid typed input both preserve the state.
example (n κ : ℕ) (s : Bool × Bool × ℕ) :
    (Registers.model n κ).step 1 (encodeTuple [bits true]) s =
      PMF.pure ([], s) := by
  simp [Registers.model]

example (n κ : ℕ) (s : Bool × Bool × ℕ) :
    (Registers.model n κ).step 0 [] s = PMF.pure ([], s) := by
  have bad : (fromBits [] : Option Bool) = none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro b hb
    have := HasBits.fromBits_eq_some.mp hb
    cases this
  simp [Registers.model, bad]

-- A single product-valued reply must unpack into the outputs expected by a game.
example (b : Bool) (n : ℕ) :
    let E : Ext := { ops := 1, answer := fun _ _ ↦ PMF.pure (bits (b, n)) }
    (DSL.StatefulOracle.call 0 [] : Call (Bool × ℕ)).run E [] =
      PMF.pure ([bits b, bits n], [(0, [], bits (b, n))]) := by
  simp [DSL.StatefulOracle.call, Call.run, Ext.query, Outs.arity, Outs.encodeOuts, PMF.pure_map]

-- Running through the history interface reveals the same hidden coin twice.
private noncomputable def readTwice :
    ProbOracleComp (fun _ : Fin 3 × Bits ↦ Bits) (Bits × Bits × Bits) := do
  let a ← ProbOracleComp.query (0, bits true)
  let t ← ProbOracleComp.query (2, encodeTuple [])
  let b ← ProbOracleComp.query (0, bits false)
  return (a, t, b)

example (n κ : ℕ) :
    let M := Registers.model n κ
    let E := Ext.ofImpl 3 ![true, true, false] M.toImpl
    (ProbOracleComp.runWith (fun q ↦ E.query true q.1.val q.2) readTwice []).map Prod.fst =
      (uniform Bool).map fun b ↦ (bits (b, n), bits (n + 1), bits (b, n + 1)) := by
  dsimp only
  rw [DSL.StatefulOracle.runWith_toImpl]
  simp [readTwice, Registers.model, DSL.StatefulOracle.encode, PMF.map, PMF.bind_bind,
    Function.comp_def]

-- Stateless bodies use Unit internally. An unannotated reply is a word in games.
sigaba oracle Copy where
  public algorithm Echo (x : α) :=
    y ← PMF.pure x
    y
  game EchoBool :=
    w ← Echo true
    return w ≠ bits true
  property Same := Pr[EchoBool] ≤ 0

example (κ : ℕ) (w : Bits) : Copy.cost κ (0 : Fin 1) w = 0 := rfl

example (κ : ℕ) (w : Bits) : (Copy.model κ).step 0 w () = PMF.pure (w, ()) := by
  simp [Copy.model, DSL.StatefulOracle.encode, PMF.pure_map]

/-- error: a stateful oracle needs a body for every algorithm -/
#guard_msgs in
sigaba oracle Mixed where
  public algorithms
    Foo (x : Bits) → (y : Bits)
  private algorithm Bar (x : Bits) := x

/-- error: duplicate oracle state variable -/
#guard_msgs in
sigaba oracle Ambiguous where
  state
    k : Bool := false
    k : Bool := true
  public algorithm Get () := k

/-- error: oracle state cannot shadow a setting or κ -/
#guard_msgs in
sigaba oracle HiddenSetting where
  slots
    key : Bool
  state
    key : Bool := true
  public algorithm Get () := key

/-- error: cannot shadow oracle state 'k' -/
#guard_msgs in
sigaba oracle Shadow where
  state
    k : Bool := false
  public algorithm Read (k : Bool) := k

/-- error: not an oracle state variable -/
#guard_msgs in
sigaba oracle BadWrite where
  public algorithm Set (x : Bool) := y := x; true

/-- error: every algorithm needs a cost -/
#guard_msgs in
sigaba oracle Incomplete where
  public algorithm Read () := true
  private algorithm Write () := true
  cost
    Read := 1

end SigabaNeo.DSL.Tests.StatefulOracle
