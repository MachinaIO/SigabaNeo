import SigabaNeoDSL.Syntax.Growth

open SigabaNeo

example : growth(2 ^ κ) = Growth.linearExponent := by ext <;> rfl
example : growth(κ ^ 3) = Growth.polynomial 3 (by norm_num) := by ext <;> rfl
example : (growth(2 ^ (0.292 * κ))).c = 0.292 := rfl
example : (growth(2 ^ (1/2 * κ ^ (1/3) * log κ ^ (2/3)))).e = 2/3 := rfl
example : (growth(2 ^ (κ * log κ))).d = 1 := rfl
example : size(κ) = Subst.identity := by
  show (⟨1, 1, 0, _, _⟩ : Subst) = ⟨1, 1, 0, _, _⟩; rfl
example : (size(2 * κ ^ 2 * log κ)).m = 1 := rfl
