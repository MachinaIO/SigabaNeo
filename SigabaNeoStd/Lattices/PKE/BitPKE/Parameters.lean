import SigabaNeoStd.Lattices.LWE

/-!
# Parameter schedule fixed by the one-bit public-key encryption problem

All sizes grow with the security parameter. The error in a coordinate is the
difference of two independent binomial counts. The width leaves room for the
sum of even the largest possible errors. The extra rows supply entropy for the
leftover hash lemma.
-/

namespace SigabaNeo.Lattices.PKE.BitPKE
open SigabaNeo.Lattices

def dim (κ : ℕ) := (κ + 1) ^ 3
def width (κ : ℕ) := 20 + 6 * Nat.size (κ + 1)
def noise (κ : ℕ) := κ + 1
def rows (κ : ℕ) := (dim κ + 1) * width κ + κ + 8
def matrixBits (κ : ℕ) := rows κ * dim κ * width κ

/-- The game uses the registry's degree-one Module-LWE encoding. -/
def parameters (κ : ℕ) : LWE.Params where
  n := dim κ
  m := rows κ
  q := 2 ^ width κ
  q_pos := by positivity
  secret := .uniform
  error := .cbd (noise κ)

end SigabaNeo.Lattices.PKE.BitPKE
