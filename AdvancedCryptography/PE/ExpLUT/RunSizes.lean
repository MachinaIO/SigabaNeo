import PE.ExpLUT.Circuit
import SigabaNeoStd.Circuit.Run.Sizes

/-! # Well-ordered sizes of the ExpLUT circuit -/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo (Size)
open SigabaNeo.Circuit.Run

/-- The sizes of the ExpLUT circuit are defined in order, each once. -/
theorem envOK_explutCircuit (S : ℕ) : envOK [] (explutCircuit S).sizes = true := by
  have key : ∀ (seen : List String) (l : List (String × Size)),
      envOK seen (l.map fun d => if d.1 = "S" then (d.1, .const S) else d) =
        envOK seen (l.map fun d => if d.1 = "S" then (d.1, .const 0) else d) := by
    intro seen l
    induction l generalizing seen with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨x, e⟩ := p
      by_cases hx : x = "S"
      · simp only [List.map_cons, if_pos hx, envOK, Size.vars, ih]
      · simp only [List.map_cons, if_neg hx, envOK, ih]
  unfold explutCircuit
  rw [key]
  decide +kernel

end AdvancedCryptography.ExpLUT.Arch
