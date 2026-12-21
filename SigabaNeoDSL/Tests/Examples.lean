import SigabaNeoDSL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Loop

/-! Examples of the DSL (docs/DSL.md). -/

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- Predicate encryption (BTVW17, Section 3.2). -/
sigaba primitive PredicateEncryption where
  types
    MPK MSK SK CT Attr Msg
    Pred ⊆ Attr → Bool

  given (unary κ)

  algorithms
    Setup  ()                             → (mpk : MPK, msk : MSK)  randomized
    KeyGen (msk : MSK, C : Pred)          → (sk : SK)               randomized
    Enc    (mpk : MPK, x : Attr, μ : Msg) → (ct : CT)               randomized
    Dec    (sk : SK, C : Pred, ct : CT)   → (μ : Msg)

  game DecryptionError :=
    ((x : Attr), (C : Pred), (μ : Msg)) ← receive
    require C x
    (mpk, msk) ← Setup
    sk ← KeyGen msk C
    ct ← Enc mpk x μ
    μ' ← Dec sk C ct
    return μ' ≠ μ

  game AttributeHiding (Sim : (mpk : MPK) → (ct : CT)) (isReal : Bool) :=
    (x : Attr) ← receive
    (mpk, msk) ← Setup
    send mpk
    oracle KeyGenO (C : Pred) := require ¬ C x; KeyGen msk C
    oracle Challenge (μ : Msg) once := if isReal then Enc mpk x μ else Sim mpk

  requirement Correct (t : Growth) := Pr[DecryptionError] ≤ 1 / t
  requirement Hiding  (t : Growth) := ∃ Sim, DecisionHard (AttributeHiding Sim) at t

#sigaba_show PredicateEncryption

/-- A random oracle with `ℓ κ`-bit outputs, programmable by simulators. -/
sigaba oracle RandomOracle where
  slots
    ℓ : ℕ → ℕ

  public algorithms
    Hash    (x : α) → (h : BitVec (ℓ κ))
  private algorithms
    Program (x : α, h : BitVec (ℓ κ)) → (ok : Bool)

  cost
    Hash    := κ + |x|
    Program := κ + |x|

  game Lazy (isReal : Bool) :=
    var T : Bits ⇀ BitVec (ℓ κ) := ∅
    oracle H (x : Bits) :=
      if isReal then Hash x
      else match T x with
        | some h => h
        | none => h ← $ BitVec (ℓ κ); T x := h; h

  game LazyProgrammable (isReal : Bool) :=
    var T : Bits ⇀ BitVec (ℓ κ) := ∅
    oracle H (x : Bits) :=
      if isReal then Hash x
      else match T x with
        | some h => h
        | none => h ← $ BitVec (ℓ κ); T x := h; h
    oracle P (x : Bits, h : BitVec (ℓ κ)) :=
      if isReal then Program x h
      else if (T x).isSome then false
      else T x := h; true

  property Random       := Adv[Lazy] = 0
  property Programmable := Adv[LazyProgrammable] = 0

example (ℓ : ℕ → ℕ) : (RandomOracle ℓ).ops = 2 := rfl

/-- Two-message key agreement. -/
sigaba primitive KeyAgreement where
  types
    M₁ M₂ St Key
  given (unary κ)

  algorithms
    Alice₁ ()                 → (m₁ : M₁, st : St)  randomized
    Bob    (m₁ : M₁)          → (m₂ : M₂, k : Key)  randomized
    Alice₂ (st : St, m₂ : M₂) → (k : Key)

  game KeyMismatch :=
    (m₁, st) ← Alice₁
    (m₂, kB) ← Bob m₁
    kA ← Alice₂ st m₂
    return kA ≠ kB

  game KeyRecovery :=
    (m₁, st) ← Alice₁
    (m₂, k) ← Bob m₁
    send (m₁, m₂)
    k' ← receive
    return k' = k

  requirement Correct (δ : ℝ) := Pr[KeyMismatch] ≤ δ
  requirement Secure (t : Growth) := SearchHard KeyRecovery at t

/-- Key agreement with a quadratic gap in the random-oracle model. -/
sigaba problem QuadraticKeyAgreement : KeyAgreement where
  M₁ M₂ St Key := ?
  implementation := ?
  Correct.δ := 1 / 2
  Secure.t  := growth(κ ^ 2)
  cost Alice₁ Bob Alice₂ := ?
  oracles
    RO := RandomOracle
      ℓ := fun κ => 4 * Nat.log2 (κ + 1) + 8
    Short := RandomOracle
      ℓ := fun κ => κ

#check QuadraticKeyAgreement

/-! ### Assumptions -/

/-- Decision LWE (illustration). -/
sigaba assumption ToyLWE where
  slots
    m : ℕ
    k : ℕ
    q : ℕ
  decision (isReal : Bool) :=
    A ← $ Matrix (Fin m) (Fin k) (ZMod (q+2))
    s ← $ (Fin k → ZMod (q+2))
    u ← $ (Fin m → ZMod (q+2))
    send (A, if isReal then A.mulVec s else u)

/-- Search LWE without error (illustration). -/
sigaba assumption ToySearch where
  slots
    m : ℕ
    k : ℕ
    q : ℕ
  search :=
    A ← $ Matrix (Fin m) (Fin k) (ZMod (q+2))
    s ← $ (Fin k → ZMod (q+2))
    send (A, A.mulVec s)
    w ← receive
    return w = s

sigaba assumption ToyLWE.Square where
  slots
    k : ℕ
    q : ℕ
  alias ToyLWE
    k := k
    m := k
    q := q

/-- A problem posed with an assumption. -/
sigaba problem ToyPE : PredicateEncryption where
  Attr := Fin (κ + 1) → Bool
  Msg  := Bool
  Pred := { Desc := Fin (κ + 1), eval := fun i x => x i }
  MPK MSK SK CT := ?
  implementation := ?
  Correct.t := growth(2 ^ κ)
  Hiding.t  := growth(2 ^ κ)
  cost Setup KeyGen Enc Dec := ?
  assumptions
    Square (θ : ℕ) := ToyLWE.Square
      k := κ
      q := κ ^ θ
      strength growth(2 ^ (0.292 * κ))

#check ToyPE.premise.Square

/-- The example below checks names, shapes, initial strength, and field order. -/
sigaba primitive Example where
  types
    Msg
  given (unary κ)
  algorithms
    Echo (m : Msg) → (out : Msg) randomized
  requirement Simple := True
  requirement Other := True

def shapeRate (θ : ℕ) := if θ = 0 then growth(2 ^ κ) else growth(2 ^ (2 * κ))

sigaba problem Task : Example where
  Msg := ?
  implementation := ?
  cost Echo := ?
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

open Cslib Turing MultiTapeMachine MultiTapePTM RepeatUntilBlank

/-- The test primitive has two trivial requirements. A zero clock suffices. -/
def idleMachine (ops : ℕ) : Machine ops where
  tapes := 0
  states := 1
  time := 0
  machine := {
    initial := 0
    tr := fun _ _ _ _ _ => .step (idle none) (fun _ => none) (fun _ => 0) }

def idleImpl (ops : ℕ) (_ : ℕ) : Impl Example.sig ops where
  machine _ := idleMachine ops
  deterministic _ _ _ _ _ _ := rfl

theorem idle_cost {ops : ℕ} (c : ℕ → Fin ops × List Bool → ℕ) :
    CostRate.Matches (fun κ => ((idleImpl ops κ).machine .Echo).executionCost (c κ)) ⊥ := by
  refine ⟨(idleMachine ops).descLen, Filter.Eventually.of_forall fun κ => ?_⟩
  refine ⟨Machine.executionCost_pos _ _, ?_⟩
  change (idleMachine ops).descLen + (idleMachine ops).pathCost (c κ) ≤ _
  suffices (idleMachine ops).pathCost (c κ) ≤ 0 by omega
  apply Machine.pathCost_le
  intro x
  simp only [MultiTapePTM.runOracle, MultiTapePTM.run, idleMachine, MultiTapePTM.runFrom_zero]
  exact .pure _ _

sigaba submission Answer : Task where
  Msg := Bits
  implementation := idleImpl 2
  oracles := [Short]
  cost
    Echo := bounded
  Other assumes B, A (shape := 1) at size κ with growth(2 ^ κ)
  Simple assumes nothing
  proof
    Simple := fun _ _ _ _ => trivial
    cost Echo := idle_cost Answer.data.oracle.queryCost
    Other := fun _ _ _ _ => trivial

example : Answer.data.deps .Simple = [] := rfl
example : Answer.data.uses = [(⟨1, by decide⟩ : Fin 2)] := rfl
example : Answer.data.deps .Other =
    [Task.premise.B () size(κ) growth(2 ^ κ), Task.premise.A 1 size(κ) growth(2 ^ κ)] := rfl
example : DSL.Spec Answer.data := Answer.1

/-- The initial proof persists even if a later schedule no longer covers B. -/
example : ¬ Answer.data.Valid (fun _ _ => growth(κ ^ 2)) := by
  intro valid
  have h := valid .Other (Task.premise.B () size(κ) growth(2 ^ κ)) (List.mem_cons_self ..)
  exact (show ¬ (growth(κ ^ 2)).covers size(κ) growth(2 ^ κ) by decide +kernel) h

end SigabaNeo.DSL.Tests
