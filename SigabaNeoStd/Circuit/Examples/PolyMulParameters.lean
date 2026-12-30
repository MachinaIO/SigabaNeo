import SigabaNeoDSL.Vocab.NandCosts

/-! The product implementations share the same rounded transform size. -/
namespace SigabaNeo.Circuit.Examples.PolyMul

def productParameters : NandParameters where
  rates := [("H", ⟨1, 0⟩), ("L", ⟨0, 1⟩)]
  value k name := if name = "H" then 2 ^ Nat.clog 2 k else Nat.clog 2 k
  sound := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact IsTheta.kappa.two_pow_clog
    · exact IsTheta.kappa.clog (by decide)

end SigabaNeo.Circuit.Examples.PolyMul
