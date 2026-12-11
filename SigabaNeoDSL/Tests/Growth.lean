import SigabaNeoDSL.Syntax.Growth

open SigabaNeo

example : growth(2 ^ n) = Growth.linearExponent := by ext <;> rfl
example : growth(n ^ 3) = Growth.polynomial 3 (by norm_num) := by ext <;> rfl
example : (growth(2 ^ (0.292 * n))).c = 0.292 := rfl
example : (growth(2 ^ (1/2 * n ^ (1/3) * log n ^ (2/3)))).e = 2/3 := rfl
example : (growth(2 ^ (n * log n))).d = 1 := rfl
