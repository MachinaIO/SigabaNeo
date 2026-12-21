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
  assumptions := ? ⊆ []
  oracles     := ? ⊆ [RandomOracle (fun κ => 4 * Nat.log2 (κ + 1) + 8)]

#check QuadraticKeyAgreement

/-- A submission with a given implementation, in the random-oracle model. -/
sigaba submission SomeKeyAgreement
    (impl : ℕ → Impl KeyAgreement.sig (RandomOracle (fun κ => 4 * Nat.log2 (κ + 1) + 8)).ops) :
    QuadraticKeyAgreement where
  M₁ M₂ St Key := Bits
  implementation := impl
  cost
    Alice₁ := growth(κ ^ 1)
    Bob    := growth(κ ^ 1)
    Alice₂ := bounded
  oracles := [RandomOracle (fun κ => 4 * Nat.log2 (κ + 1) + 8)]
  Correct assumes nothing
  Secure  assumes nothing

#check fun impl => (Spec (SomeKeyAgreement impl) : Prop)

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

sigaba register ToyLWE.registered (θ : ℕ)
  strength growth(2 ^ (0.292 * κ))
  at size κ := ToyLWE (2 * κ) κ (κ ^ θ + 2)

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
  assumptions := ? ⊆ [ToyLWE.registered]
  oracles     := ? ⊆ []

/-- A submission to it. -/
sigaba submission ToyPESub (S : ℕ) (impl : ℕ → Impl PredicateEncryption.sig) : ToyPE S where
  MPK := Bits; MSK := Bits; SK := Bits; CT := Bits
  implementation := impl
  cost
    Setup  := growth(κ ^ 2)
    KeyGen := growth(κ ^ 2)
    Enc    := growth(κ ^ 2)
    Dec    := growth(κ ^ 2)
  oracles := []
  Correct assumes nothing
  Hiding  assumes ToyLWE.registered (shape := 2) at size κ with growth(2 ^ κ)

example (S : ℕ) impl : (ToyPESub S impl).deps .Correct = [] := rfl

/-- A problem with a proposition among its binders: its premises still elaborate. -/
sigaba problem ToyPEPos (S : ℕ) (hS : 0 < S) : PredicateEncryption where
  Attr := Fin (κ + S) → Bool
  Msg  := Bool
  Pred := { Desc := Fin (κ + S), eval := fun i x => x i }
  MPK MSK SK CT := ?
  implementation := ?
  Correct.t := growth(2 ^ κ)
  Hiding.t  := growth(2 ^ κ)
  cost Setup KeyGen Enc Dec := ?
  assumptions := ? ⊆ [ToyLWE.registered]
  oracles     := ? ⊆ []

example (S : ℕ) (hS : 0 < S) : (ToyPEPos.premise0 S hS 2 size(κ) growth(2 ^ κ)).T = growth(2 ^ κ) :=
  rfl

end SigabaNeo.DSL.Tests
