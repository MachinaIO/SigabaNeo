import Cslib.Crypto.Negligible
import SigabaNeoDSL
import SigabaNeoStd.Crypto.BooleanCircuit
import SigabaNeoStd.Crypto.Game

/-! Circuit classes and quantitative conditions for strong exponentially efficient iO. -/

namespace SigabaNeo.Primitives.strongXiO

open SigabaNeo.Crypto Cslib
open scoped NNReal

/-- At each security parameter the problem fixes the source descriptions, the circuits
they represent and the output format. The output encoding can include padding. -/
structure Params where
  n : ℕ
  m : ℕ
  Desc : Type
  [hasBits : DSL.HasBits Desc]
  circuit : Desc → BooleanCircuit n m
  width : ℕ
  width_pos : 0 < width
  decode : BitVec width → Option (BooleanCircuit n m)

attribute [instance] Params.hasBits

/-- A malformed circuit is an evaluation error, even when the output width is correct. -/
def Params.CorrectAt (p : Params) (C : p.Desc) (x : BitString p.n) (c : BitVec p.width) : Prop :=
  (p.decode c).map (fun C' ↦ C'.eval Circuits.fullInterpretation x) =
    some ((p.circuit C).eval Circuits.fullInterpretation x)

/-- Equal gate counts and equality on the whole input domain. -/
def Params.Eligible (p : Params) (C₀ C₁ : p.Desc) : Prop :=
  (p.circuit C₀).size = (p.circuit C₁).size ∧
    ∀ x, (p.circuit C₀).eval Circuits.fullInterpretation x =
      (p.circuit C₁).eval Circuits.fullInterpretation x

/-- Definition 3.13. A polynomial-size family sees only the obfuscated description.
Its negligible upper bound must work for every eligible pair at every index. -/
def Indistinguishable (p : ℕ → Params) (obf : (κ : ℕ) → (p κ).Desc → PMF DSL.Bits) : Prop :=
  ∀ D : (κ : ℕ) → BooleanCircuit (p κ).width 1,
    PolynomiallyBounded (fun κ ↦ (D κ).size) →
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ κ (C₀ C₁ : (p κ).Desc), (p κ).Eligible C₀ C₁ →
        |circuitAcceptProb (D κ) (obf κ C₀) - circuitAcceptProb (D κ) (obf κ C₁)| ≤ (ε κ : ℝ)

/-- Read the single output of the actual graph on the DSL input `(1^κ, C)`.
The plain model has no external oracle channels. -/
def Secure {Alg : Type} {sig : Alg → AlgSig} {ops : ℕ} (p : ℕ → Params)
    (impl : ℕ → Impl sig ops) (a : Alg) : Prop :=
  ∃ h : ops = 0, Indistinguishable p fun κ C ↦
    out1 (h ▸ impl κ) a (DSL.bits (DSL.unary κ)) [DSL.bits C]

/-- The randomized obfuscator must run in polynomial time in its input length, as
required in Definition 3.13. The input consists of the unary index and the description. -/
def PolynomialTime (p : ℕ → Params) (cost : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ κ (C : (p κ).Desc), cost κ ≤ c * (κ + (DSL.bits C).length + 1) ^ d

/-- Definition 3.14. One polynomial bounds the overhead uniformly in the security
parameter and the source circuit. The exponent uses the input length in bits. -/
def Efficient (p : ℕ → Params) (γ : Set.Ico (0 : ℝ) 1) (cost : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ κ (C : (p κ).Desc),
    (cost κ : ℝ) ≤ (2 : ℝ) ^ (γ.val * (p κ).n) *
      (c * ((κ : ℝ) + ((p κ).circuit C).size + 1) ^ d)

end SigabaNeo.Primitives.strongXiO
