import SigabaNeoDSL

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
sigaba oracle RandomOracle (ℓ : ℕ → ℕ) where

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
    RO := RandomOracle (fun κ => 4 * Nat.log2 (κ + 1) + 8)
    Short := RandomOracle (fun κ => κ)

#check QuadraticKeyAgreement

/-! ### Assumptions -/

/-- Decision LWE (illustration). -/
sigaba assumption ToyLWE (m k q : ℕ) [NeZero q] (isReal : Bool) : decision :=
  A ← $ Matrix (Fin m) (Fin k) (ZMod q)
  s ← $ (Fin k → ZMod q)
  u ← $ (Fin m → ZMod q)
  send (A, if isReal then A.mulVec s else u)

/-- Search LWE without error (illustration). -/
sigaba assumption ToySearch (m k q : ℕ) [NeZero q] : search :=
  A ← $ Matrix (Fin m) (Fin k) (ZMod q)
  s ← $ (Fin k → ZMod q)
  send (A, A.mulVec s)
  w ← receive
  return w = s

sigaba assumption ToyLWE.Square (k q : ℕ) [NeZero q] := ToyLWE k k q

/-- A problem posed with an assumption. -/
sigaba problem ToyPE (S : ℕ) : PredicateEncryption where
  Attr := Fin (κ + S + 1) → Bool
  Msg  := Bool
  Pred := { Desc := Fin (κ + S + 1), eval := fun i x => x i }
  MPK MSK SK CT := ?
  implementation := ?
  Correct.t := growth(2 ^ κ)
  Hiding.t  := growth(2 ^ κ)
  cost Setup KeyGen Enc Dec := ?
  assumptions
    Square (θ : ℕ) := ToyLWE (2 * κ) κ (κ ^ θ + 2)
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

sigaba problem Task (n : ℕ) : Example where
  Msg := ?
  implementation := ?
  cost Echo := ?
  assumptions
    A (θ : ℕ) := ToyLWE (κ + n) θ 2
      strength shapeRate θ
    B := ToyLWE (κ + n) κ 2
      strength growth(2 ^ κ)
  oracles
    Long := RandomOracle (fun κ => κ + n)
    Short := RandomOracle (fun _ => n)

example (n θ : ℕ) : Task.strength.A n θ = shapeRate θ := rfl
example (n θ : ℕ) : (Task.assumptions n 0).H θ = Task.strength.A n θ := rfl

sigaba submission Answer (n : ℕ) (impl : ℕ → Impl Example.sig 2)
    (hc : CostRate.Matches (fun κ => ((impl κ).machine .Echo).executionCost
      ((Oracle.join [RandomOracle (fun _ => n)]).queryCost κ)) ⊥) : Task n where
  Msg := Bits
  implementation := impl
  oracles := [Short]
  cost
    Echo := bounded
  Other assumes B, A (shape := 1) at size κ with growth(2 ^ κ)
  Simple assumes nothing
  proof
    Simple := fun _ _ _ _ => trivial
    cost Echo := hc
    Other := fun _ _ _ _ => trivial

example (n : ℕ) impl hc : (Answer.data n impl hc).deps .Simple = [] := rfl
example (n : ℕ) impl hc : (Answer.data n impl hc).uses = [(⟨1, by decide⟩ : Fin 2)] := rfl
example (n : ℕ) impl hc : (Answer.data n impl hc).deps .Other =
    [Task.premise.B n () size(κ) growth(2 ^ κ),
     Task.premise.A n 1 size(κ) growth(2 ^ κ)] := rfl
example (n : ℕ) impl hc : DSL.Spec (Answer.data n impl hc) := (Answer n impl hc).1

/-- The initial proof persists even if a later schedule no longer covers B. -/
example (n : ℕ) impl hc :
    ¬ (Answer.data n impl hc).Valid (fun _ _ => growth(κ ^ 2)) := by
  intro valid
  have h := valid .Other (Task.premise.B n () size(κ) growth(2 ^ κ)) (List.mem_cons_self ..)
  exact (show ¬ (growth(κ ^ 2)).covers size(κ) growth(2 ^ κ) by decide +kernel) h

end SigabaNeo.DSL.Tests
