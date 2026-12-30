import SigabaNeoDSL.Syntax.Size

open SigabaNeo

example : growth(2 ^ κ) = Size.linearExponent := by ext <;> rfl
example : growth(κ ^ 3) = Size.polynomial 3 (by norm_num) := by ext <;> rfl
example : (growth(2 ^ (0.292 * κ))).c = 0.292 := rfl
example : (growth(2 ^ (1/2 * κ ^ (1/3) * log κ ^ (2/3)))).e = 2/3 := rfl
example : (growth(2 ^ (κ * log κ))).d = 1 := rfl
example : size(κ) = Subst.identity := by
  show (⟨1, 1, 0, _, _⟩ : Subst) = ⟨1, 1, 0, _, _⟩; rfl
example : (size(2 * κ ^ 2 * log κ)).m = 1 := rfl

example : growth(2 ^ (κ * κ ^ (1/2) * log κ * log κ ^ (-1))) =
    growth(2 ^ (κ ^ (3/2))) := by decide +kernel
example : (size(κ * κ ^ 2 * log κ * log κ)).k = 3 := by decide +kernel
example : (size(κ * κ ^ 2 * log κ * log κ)).m = 2 := by decide +kernel
example : (growth(κ ^ 3)).covers size(κ ^ 2) (growth(κ ^ 6)) := by decide +kernel

example : True := by
  fail_if_success have : Size := growth(2 ^ κ)
  fail_if_success have : ℕ := Size.linearExponent.evalK 128
  fail_if_success have : Size .bound := growth(3 ^ κ)
  trivial

/-- error: unsolved goals
⊢ False -/
#guard_msgs in
example : Size .bound := growth(2 ^ (κ ^ 0))
