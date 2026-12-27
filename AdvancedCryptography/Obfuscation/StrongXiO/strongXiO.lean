import Obfuscation.StrongXiO.Spec

/-!
# Strong exponentially efficient indistinguishability obfuscation

Kitagawa, Nishimaki and Tanaka, *Indistinguishability Obfuscation for All Circuits
from Secret-Key Functional Encryption* (ePrint 2017/361), Definitions 3.13 and 3.14.

The problem fixes the circuit class and compression factor. The randomized algorithm
returns a circuit description. Evaluation uses the public circuit semantics. The security
condition quantifies over pairs directly, so the distinguisher need not generate them.
-/

namespace SigabaNeo.Primitives

open Cslib SigabaNeo.DSL

/-- Perfect functionality, negligible distinguishing advantage and a uniform time bound. -/
sigaba primitive strongXiO where
  slots
    p : ℕ → strongXiO.Params
    γ : Set.Ico (0 : ℝ) 1

  given (DSL.unary κ)
  algorithms
    Obf (C : (p κ).Desc) → (c : BitVec (p κ).width) randomized

  game EvaluationError :=
    ((C : (p κ).Desc), (x : BitString (p κ).n)) ← receive
    c ← Obf C
    return ¬ (p κ).CorrectAt C x c

  requirement Functionality := Pr[EvaluationError] ≤ 0
  requirement Indistinguishability := strongXiO.Secure p sgbImpl .Obf
  requirement PolynomialTime :=
    strongXiO.PolynomialTime p (fun i ↦ ((sgbImpl i).program .Obf).cost)
  requirement Efficiency :=
    strongXiO.Efficient p γ (fun i ↦ ((sgbImpl i).program .Obf).cost)

end SigabaNeo.Primitives
