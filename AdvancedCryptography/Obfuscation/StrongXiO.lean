import Obfuscation.StrongXiO.Params
import SigabaNeoStd.Crypto.Game

/-!
# Strong exponentially efficient indistinguishability obfuscation

Kitagawa, Nishimaki and Tanaka, *Indistinguishability Obfuscation for All Circuits
from Secret-Key Functional Encryption* (ePrint 2017/361), Definitions 3.13 and 3.14.

The problem fixes a constant `0 ≤ γ < 1` and the following data `p κ` at each security
parameter `κ`. Write `n` for the input length in bits and `m` for the output length.

* `Desc` is the type of source descriptions. `circuit C` is the Boolean circuit with `n`
  inputs and `m` outputs described by `C`.
* `width > 0` is the length of the obfuscation in bits. Its format is up to the submission.
* All circuits use the full binary basis. Each two-input Boolean operation or constant
  counts as one gate. Wires are free. Bit vectors are read least significant bit first.

Both algorithms receive `1^κ` and have no external oracle channels. Randomized `Obf`
produces a public obfuscation `c`. Deterministic `Eval` is a separate submitted program
that receives only `c` and `x` in addition to `1^κ`.
-/

namespace SigabaNeo.Primitives

open SigabaNeo.DSL

/-- Strong iO with a uniform exponential efficiency bound on the obfuscator. -/
sigaba primitive StrongXiO where
  slots
    p : ℕ → StrongXiO.Params
    γ : Set.Ico (0 : ℝ) 1

  given (DSL.unary κ)
  algorithms
    Obf  (C : (p κ).Desc) → (c : BitVec (p κ).width) randomized
    Eval (c : BitVec (p κ).width, x : BitVec (p κ).n) → (y : BitVec (p κ).m)

  -- The adversary sees the obfuscation before it chooses the input.
  game EvaluationError :=
    (C : (p κ).Desc) ← receive
    c ← Obf C
    send c
    (x : BitVec (p κ).n) ← receive
    y ← Eval c x
    return StrongXiO.word y ≠ (p κ).run C x

  -- Guess which of two equivalent circuits was obfuscated.
  game LeftRight (b : Bool) :=
    ((C₀ : (p κ).Desc), (C₁ : (p κ).Desc)) ← receive
    require (p κ).Equivalent C₀ C₁
    c ← Obf (if b then C₁ else C₀)
    send c

  requirement Functionality (t : Size .bound) := Pr[EvaluationError] ≤ 1 / t
  requirement Indistinguishability (t : Size .bound) := DecisionHard LeftRight at t

  -- The DSL has no cost claims, so the efficiency bounds are plain propositions.
  -- The exponent uses the number of input bits; the overhead uses κ and the gate count.
  requirement Efficiency :=
    ∃ c d : ℕ, ∀ k (C : (p k).Desc),
      (((sgbImpl k).program .Obf).cost : ℝ) ≤ (2 : ℝ) ^ (γ.val * (p k).n) *
        (c * ((k : ℝ) + ((p k).circuit C).size + 1) ^ d)

  requirement EvalPolynomialTime :=
    ∃ c d : ℕ, ∀ k,
      ((sgbImpl k).program .Eval).cost ≤ c * (k + (p k).width + (p k).n + 1) ^ d

end SigabaNeo.Primitives
