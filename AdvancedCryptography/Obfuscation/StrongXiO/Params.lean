import SigabaNeoDSL
import SigabaNeoStd.Crypto.BooleanCircuit

/-! Problem parameters for strong XiO. -/

namespace SigabaNeo.Primitives.StrongXiO

open Cslib SigabaNeo.Crypto

/-- At each security parameter the problem fixes the source descriptions, the circuits
they represent and the length of an obfuscation. The output encoding can include padding. -/
structure Params where
  n : ℕ
  m : ℕ
  Desc : Type
  [hasBits : DSL.HasBits Desc]
  «circuit» : Desc → BooleanCircuit n m
  width : ℕ
  width_pos : 0 < width

attribute [instance] Params.hasBits

/-- The bit order of the DSL's fixed-width words: least significant bit first. -/
def word {n : ℕ} (v : BitVec n) : BitString n := fun i ↦ v.getLsbD i

/-- The output of the circuit described by `C` on the input `x`. -/
def Params.run (p : Params) (C : p.Desc) (x : BitVec p.n) : BitString p.m :=
  (p.circuit C).eval Cslib.Circuits.fullInterpretation (word x)

/-- Two descriptions of circuits with the same gate count and the same function. -/
def Params.Equivalent (p : Params) (C₀ C₁ : p.Desc) : Prop :=
  (p.circuit C₀).size = (p.circuit C₁).size ∧
    ∀ x, (p.circuit C₀).eval Cslib.Circuits.fullInterpretation x =
      (p.circuit C₁).eval Cslib.Circuits.fullInterpretation x

end SigabaNeo.Primitives.StrongXiO
