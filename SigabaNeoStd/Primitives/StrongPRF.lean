import SigabaNeoDSL

/-!
# Strong pseudorandom functions

Diamond iO², §3.4, Definition 1. The input and output lengths are public. The adversary
can choose queries adaptively.
-/

namespace SigabaNeo.Primitives

open SigabaNeo.DSL

/-- A deterministic keyed evaluator with adaptive real-or-random security. -/
sigaba primitive StrongPRF where
  slots
    ℓ_in : ℕ → ℕ
    ℓ_out : ℕ → ℕ

  given (unary κ, unary (ℓ_in κ), unary (ℓ_out κ))
  algorithms
    Eval (k : BitVec κ, x : BitVec (ℓ_in κ)) → (y : BitVec (ℓ_out κ))

  game InvalidOutput :=
    ((k : BitVec κ), (x : BitVec (ℓ_in κ))) ← receive
    y ← Eval k x
    return false

  game RealOrRandom (isReal : Bool) :=
    k ← $ BitVec κ
    var T : BitVec (ℓ_in κ) ⇀ BitVec (ℓ_out κ) := ∅
    oracle F (x : BitVec (ℓ_in κ)) :=
      if isReal then Eval k x
      else match T x with
        | some y => y
        | none => y ← $ BitVec (ℓ_out κ); T x := y; y

  -- The output type tells the DSL how to decode Eval's bits. A decoding fault counts
  -- as a win in InvalidOutput, which otherwise returns false. DecisionHard is asymptotic,
  -- so we separately require zero faults for every κ and every valid (k, x).
  requirement WellFormed := Pr[InvalidOutput] ≤ 0
  requirement Pseudorandom (t : Size .bound) := DecisionHard RealOrRandom at t

end SigabaNeo.Primitives
