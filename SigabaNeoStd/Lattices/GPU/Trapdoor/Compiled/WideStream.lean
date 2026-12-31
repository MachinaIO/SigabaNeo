import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Words

/-!
# Arithmetic of the compiled wide division stream

The compiler lowers a division of a wide numerator by a 64-bit divisor to a schoolbook
loop over 32-bit limbs. One iteration divides `a * 2^32 + b` by the divisor `d`, where
`a` is the remainder of the previous iteration and `b` the next limb. `part` is the
quotient limb of one iteration and `rest` its remainder.

The theorems below state what four such iterations compute. They are pure arithmetic
over `ℕ`: `shoup` identifies the two low quotient limbs of the doubled numerator with
`Transform.shoup64`, and `residue` identifies the last remainder with the residue of the
four-limb numerator, as used by the matrix multiplication.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

/-- The quotient limb of one iteration with incoming remainder `a` and limb `b`. -/
def part (d a b : ℕ) : ℕ := (a * 2 ^ 32 + b) / d

/-- The outgoing remainder of one iteration with incoming remainder `a` and limb `b`. -/
def rest (d a b : ℕ) : ℕ := (a * 2 ^ 32 + b) % d

/-- One iteration is a Euclidean division of `a * 2^32 + b`. -/
theorem part_rest (d a b : ℕ) : d * part d a b + rest d a b = a * 2 ^ 32 + b :=
  Nat.div_add_mod _ _

theorem rest_lt {d : ℕ} (hd : 0 < d) (a b : ℕ) : rest d a b < d :=
  Nat.mod_lt _ hd

/-- A quotient limb fits in 32 bits when the incoming remainder is reduced. -/
theorem part_lt {d a b : ℕ} (ha : a < d) (hb : b < 2 ^ 32) : part d a b < 2 ^ 32 := by
  have hd : 0 < d := by omega
  rw [part, Nat.div_lt_iff_lt_mul hd]
  have h : (a + 1) * 2 ^ 32 ≤ d * 2 ^ 32 := Nat.mul_le_mul_right _ ha
  omega

/-- Reducing the incoming remainder does not change the outgoing one. -/
theorem rest_mod (d x c : ℕ) : rest d (x % d) c = (x * 2 ^ 32 + c) % d := by
  rw [rest, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

/-- The first iteration, with no incoming remainder, reduces its limb. -/
theorem rest_zero (d b : ℕ) : rest d 0 b = b % d := by
  rw [rest, Nat.zero_mul, Nat.zero_add]

/-- The two low quotient limbs of `(2 * w) * 2^64 / (2 * p)` are `Transform.shoup64 w p`. -/
theorem shoup {w p : ℕ} (h : w < p) (hp : p < 2 ^ 31) :
    let d := 2 * p
    let r := rest d 0 (2 * w)
    let r' := rest d r 0
    part d r 0 * 2 ^ 32 + part d r' 0 = Transform.shoup64 w p := by
  intro d r r'
  have _ := hp
  have hd : 0 < d := by omega
  have hr : r = 2 * w := by
    rw [show r = rest d 0 (2 * w) from rfl, rest_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have e : d * part d r 0 + r' = r * 2 ^ 32 := by
    simpa using part_rest d r 0
  have key : 2 * (w * 2 ^ 64) = r' * 2 ^ 32 + d * (part d r 0 * 2 ^ 32) := by
    have : 2 * (w * 2 ^ 64) = r * 2 ^ 32 * 2 ^ 32 := by rw [hr]; ring
    rw [this, ← e]; ring
  rw [Transform.shoup64_eq h, ← Nat.mul_div_mul_left (w * 2 ^ 64) p (by norm_num : 0 < 2),
    key, Nat.add_mul_div_left _ _ hd, Nat.add_comm, show part d r' 0 = r' * 2 ^ 32 / d from by
      rw [part, Nat.add_zero]]

/-- Four iterations leave the residue of the four-limb numerator. -/
theorem residue (d b c e f : ℕ) :
    rest d (rest d (rest d (rest d 0 b) c) e) f =
      (((b * 2 ^ 32 + c) * 2 ^ 32 + e) * 2 ^ 32 + f) % d := by
  rw [rest_zero, rest_mod, rest_mod, rest_mod]

/-- With the divisor and the numerator both doubled, halving the last remainder gives
the residue modulo `p`. -/
theorem residue_half {p x b c e f : ℕ}
    (hx : ((b * 2 ^ 32 + c) * 2 ^ 32 + e) * 2 ^ 32 + f = 2 * x) :
    rest (2 * p) (rest (2 * p) (rest (2 * p) (rest (2 * p) 0 b) c) e) f / 2 = x % p := by
  rw [residue, hx, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
