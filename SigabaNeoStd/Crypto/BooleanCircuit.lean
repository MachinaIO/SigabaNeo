import Cslib.Computability.Circuit.Basic
import CslibFrontier.Foundations.Data.BitString.List
import Cslib.Probability.PMF

/-! Boolean circuits for statements with a gate budget and a fixed input width. -/

namespace SigabaNeo.Crypto

open Cslib

/-- A circuit over the full binary basis. Each arbitrary two-input Boolean operation or
constant counts as one gate. Input and output wires are free. -/
abbrev BooleanCircuit (n m : ℕ) := Circuits.Circuit (Circuits.fullSignature 2 Bool) n m

/-- The probability of a one-bit output on an encoded input. The caller supplies an
`n`-bit law. The fixed-width reader pads short words with zeros and truncates long ones. -/
noncomputable def circuitAcceptProb {n : ℕ} (D : BooleanCircuit n 1) (law : PMF (List Bool)) : ℝ :=
  ((law.map fun w ↦ D.eval Circuits.fullInterpretation (BitString.ofList n w) 0) true).toReal

end SigabaNeo.Crypto
