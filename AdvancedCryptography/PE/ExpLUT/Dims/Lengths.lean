import Mathlib.Data.Nat.Log

/-!
# Public bit lengths of an ExpLUT instance

Both the circuit and the cost certificate use these integer functions.
Keeping them independent of the algorithm modules lets a search freeze the
interpretation of its cost variables while changing the algorithms.
-/

namespace AdvancedCryptography.ExpLUT.Dim

/-- `⌈log₂ 256 S⌉`. -/
def addr (S : ℕ) : ℕ := Nat.clog 2 (S * 256)

/-- The unit `(addr S + 16) (κ + 1)` of the bit lengths. -/
def unit (S κ : ℕ) : ℕ := (addr S + 16) * (κ + 1)

/-- `log₂ N`. -/
def ringExp (S κ : ℕ) : ℕ := addr S + 1 + 4 * Nat.clog 2 (κ + 1)

/-- `K`, with `q = 2^K − 1`. -/
def modBits (S κ : ℕ) : ℕ := 1024 * unit S κ ^ 2

theorem addr_add_le_unit (S κ : ℕ) : addr S + 16 ≤ unit S κ :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem addr_le_unit (S κ : ℕ) : addr S ≤ unit S κ := by
  have := addr_add_le_unit S κ
  omega

theorem sixteen_le_unit (S κ : ℕ) : 16 ≤ unit S κ := by
  have := addr_add_le_unit S κ
  omega

theorem unit_le_modBits (S κ : ℕ) : unit S κ ≤ modBits S κ := by
  have hu : 0 < unit S κ := lt_of_lt_of_le (by decide : 0 < 16) (sixteen_le_unit S κ)
  rw [modBits, Nat.pow_succ, Nat.pow_one]
  exact (Nat.le_mul_of_pos_right _ hu).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem two_le_modBits (S κ : ℕ) : 2 ≤ modBits S κ := by
  exact (show 2 ≤ 16 by decide).trans ((sixteen_le_unit S κ).trans (unit_le_modBits S κ))

end AdvancedCryptography.ExpLUT.Dim
