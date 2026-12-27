import Cslib.Crypto.Negligible
import Obfuscation.StrongXiO.Params
import SigabaNeoStd.Crypto.Game

/-!
# Strong exponentially efficient indistinguishability obfuscation

Kitagawa, Nishimaki and Tanaka, *Indistinguishability Obfuscation for All Circuits
from Secret-Key Functional Encryption* (ePrint 2017/361), Definitions 3.13 and 3.14.

The problem fixes a constant `0 ≤ γ < 1` and the following data `p κ` at each security
parameter `κ`. Write `n` for the input length in bits and `m` for the output length.

* `Desc` is the type of source descriptions, with an injective serialization `bits`.
  `circuit C` is the Boolean circuit with `n` inputs and `m` outputs described by `C`.
* `width > 0` is the length of the obfuscation in bits. The public decoder `decode`
  returns a circuit of the same arity or `none` for an invalid description.
* Evaluation applies the decoded circuit to `x`. All circuits use the full binary basis.
  Each two-input Boolean operation or constant counts as one gate. Wires are free.

The only submitted algorithm is randomized `Obf`. In the plain model it receives the
unary string `1^κ` and the source description. It has no external oracle channels.
-/

namespace SigabaNeo.Primitives

open Cslib SigabaNeo.Crypto SigabaNeo.DSL
open scoped NNReal

/-- Strong iO with perfect functionality and a uniform exponential efficiency bound. -/
sigaba primitive StrongXiO where
  slots
    p : ℕ → StrongXiO.Params
    γ : Set.Ico (0 : ℝ) 1

  given (DSL.unary κ)
  algorithms
    Obf (C : (p κ).Desc) → (c : BitVec (p κ).width) randomized

  -- The adversary chooses both C and x. A decoding failure is also an error.
  game EvaluationError :=
    ((C : (p κ).Desc), (x : BitString (p κ).n)) ← receive
    c ← Obf C
    let eval := fun D : BooleanCircuit (p κ).n (p κ).m ↦ D.eval Circuits.fullInterpretation x
    return ((p κ).decode c).map eval ≠ some (eval ((p κ).circuit C))

  requirement Functionality := Pr[EvaluationError] ≤ 0

  -- D sees the actual output bits of Obf. One negligible bound per polynomial-size
  -- family D must cover every equal-size, functionally equivalent pair at every index.
  requirement Indistinguishability :=
    ∃ h : sgbO.ops = 0,
      ∀ D : (k : ℕ) → BooleanCircuit (p k).width 1,
        PolynomiallyBounded (fun k ↦ (D k).size) →
        ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
          ∀ k (C₀ C₁ : (p k).Desc),
            ((p k).circuit C₀).size = ((p k).circuit C₁).size ∧
            (∀ x, ((p k).circuit C₀).eval Circuits.fullInterpretation x =
              ((p k).circuit C₁).eval Circuits.fullInterpretation x) →
            let view (C : (p k).Desc) :=
              out1 (h ▸ sgbImpl k) .Obf (bits (DSL.unary k)) [bits C]
            |circuitAcceptProb (D k) (view C₀) - circuitAcceptProb (D k) (view C₁)| ≤ (ε k : ℝ)

  -- Program.cost includes the graph description, input bits and execution work.
  -- Both bounds are uniform in k and C. The first uses the serialized input length.
  requirement PolynomialTime :=
    ∃ c d : ℕ, ∀ k (C : (p k).Desc),
      ((sgbImpl k).program .Obf).cost ≤ c * (k + (bits C).length + 1) ^ d

  -- The exponential factor depends on the number of input bits. The polynomial
  -- overhead depends on the security parameter and the source gate count.
  requirement Efficiency :=
    ∃ c d : ℕ, ∀ k (C : (p k).Desc),
      (((sgbImpl k).program .Obf).cost : ℝ) ≤ (2 : ℝ) ^ (γ.val * (p k).n) *
        (c * ((k : ℝ) + ((p k).circuit C).size + 1) ^ d)

end SigabaNeo.Primitives
