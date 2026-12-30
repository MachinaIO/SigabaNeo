import SigabaNeo.Trusted.Circuit.Size

/-!
# Public parameters of a NAND cost family

Some circuits use an opaque public width or a rounded dimension such as
`2 ^ ⌈log₂ (κ+1)⌉`. A rate alone would discard these distinctions. A shared
parameter environment supplies the actual functions and proves a two-sided
growth estimate for each name. Rankings fix this environment across entries.
-/

namespace SigabaNeo.Circuit

structure NandParameters where
  rates : List (String × Rate)
  value : ℕ → String → ℕ
  sound : ∀ p ∈ rates, IsTheta (fun k => value k p.1) p.2

def NandParameters.empty : NandParameters :=
  ⟨[], fun _ _ => 0, by simp⟩

end SigabaNeo.Circuit
