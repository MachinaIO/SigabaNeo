import SigabaNeoDSL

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

  requirement Correct (t : Size .bound) := Pr[DecryptionError] ≤ 1 / t
  requirement Hiding  (t : Size .bound) := ∃ Sim, DecisionHard (AttributeHiding Sim) at t

#sigaba_show PredicateEncryption

end SigabaNeo.DSL.Tests
