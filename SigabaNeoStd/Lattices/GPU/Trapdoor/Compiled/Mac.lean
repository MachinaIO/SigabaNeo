import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# Multiply-accumulate columns of the compiled `Wide` product

The generated product loops keep one shifted row of the partial product in registers. Before
row `i` the row holds `z x y i`, the part of `(x mod B^i) * y` above word `i`, with `B = 2^32`.
Column `j` of row `i` computes the 64-bit value `acc x y i j`: a 32-by-32 word product, the
incoming row word and the high half of the previous column. Its low half is word `i + j` of
`(x mod B^(i+1)) * y`, and the high half of the last column is the top word of the row.

The lemmas here are pure arithmetic over `Fixed.word`. They do not restate `Wide.product`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac

private abbrev B : ℕ := 2^32

/-- The shifted row entering row `i`: the partial product of the low `i` words of `x`,
without its low `i` words. -/
def z (x y i : ℕ) : ℕ := x % (2^32)^i * y / (2^32)^i

/-- The 64-bit multiply-accumulate value of column `j` in row `i`. -/
def acc (x y i : ℕ) : ℕ → ℕ
  | 0 => Fixed.word x i * Fixed.word y 0 + Fixed.word (z x y i) 0
  | j+1 =>
    Fixed.word x i * Fixed.word y (j+1) + Fixed.word (z x y i) (j+1) + acc x y i j / 2^32

private theorem word_eq (x i : ℕ) : Fixed.word x i = x / B^i % B := by
  rw [Fixed.word, pow_mul]

private theorem mac_lt {a w v c : ℕ} (ha : a < 2^32) (hw : w < 2^32) (hv : v < 2^32)
    (hc : c < 2^32) : a*w + v + c < 2^64 := by
  have := Nat.mul_le_mul (show a ≤ 2^32-1 by omega) (show w ≤ 2^32-1 by omega)
  omega

/-- Every column value fits 64 bits. -/
theorem acc_lt (x y i j : ℕ) : acc x y i j < 2^64 := by
  induction j with
  | zero =>
    rw [acc]
    exact mac_lt (Fixed.word_lt _ _) (Fixed.word_lt _ _) (Fixed.word_lt _ _) (by positivity)
  | succ j ih =>
    rw [acc]
    exact mac_lt (Fixed.word_lt _ _) (Fixed.word_lt _ _) (Fixed.word_lt _ _) (by omega)

/-- Closed form of a column: the truncated row sum without its low `j` words. -/
theorem acc_eq (x y i j : ℕ) :
    acc x y i j =
      (Fixed.word x i * (y % (2^32)^(j+1)) + z x y i % (2^32)^(j+1)) / (2^32)^j := by
  induction j with
  | zero => simp [acc, Fixed.word]
  | succ j ih =>
    rw [acc, ih]
    generalize Fixed.word x i = a
    generalize z x y i = t
    have hy : y % B^(j+1+1) = y % B^(j+1) + B^(j+1) * Fixed.word y (j+1) := by
      rw [word_eq, pow_succ B (j+1), Nat.mod_mul]
    have ht : t % B^(j+1+1) = t % B^(j+1) + B^(j+1) * Fixed.word t (j+1) := by
      rw [word_eq, pow_succ B (j+1), Nat.mod_mul]
    change a * Fixed.word y (j+1) + Fixed.word t (j+1) +
        (a * (y % B^(j+1)) + t % B^(j+1)) / B^j / B =
      (a * (y % B^(j+1+1)) + t % B^(j+1+1)) / B^(j+1)
    rw [hy, ht,
      show a * (y % B^(j+1) + B^(j+1) * Fixed.word y (j+1)) +
          (t % B^(j+1) + B^(j+1) * Fixed.word t (j+1)) =
        a * (y % B^(j+1)) + t % B^(j+1) +
          (a * Fixed.word y (j+1) + Fixed.word t (j+1)) * B^(j+1) by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_div_eq_div_mul, ← pow_succ,
      Nat.add_comm]

private theorem shift (x y i : ℕ) :
    x % B^(i+1) * y / B^i = Fixed.word x i * y + z x y i := by
  rw [show x % B^(i+1) * y = x % B^i * y + B^i * (Fixed.word x i * y) by
      rw [pow_succ, Nat.mod_mul, word_eq]
      ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
  rfl

private theorem word_row (x y i j : ℕ) :
    Fixed.word (x % B^(i+1) * y) (i+j) = (Fixed.word x i * y + z x y i) / B^j % B := by
  rw [word_eq, pow_add B i j, ← Nat.div_div_eq_div_mul, shift]

/-- The low half of column `j` is word `i + j` of the partial product after row `i`. -/
theorem acc_mod (x y i j : ℕ) :
    acc x y i j % 2^32 = Fixed.word (x % (2^32)^(i+1) * y) (i+j) := by
  change _ = Fixed.word (x % B^(i+1) * y) (i+j)
  rw [word_row, acc_eq]
  change _ / B^j % B = _
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (n := B^j), ← pow_succ]
  congr 1
  exact ((Nat.mod_modEq y _).mul_left _).add (Nat.mod_modEq _ _)

private theorem z_le (x y i : ℕ) : z x y i ≤ y :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right y (Nat.mod_lt _ (by positivity)).le)

/-- The high half of the last column is the top word of the row. -/
theorem acc_top {x y n : ℕ} (i : ℕ) (hy : y < 2^(32*n)) (hn : 0 < n) :
    acc x y i (n-1) / 2^32 = Fixed.word (x % (2^32)^(i+1) * y) (i+n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [pow_mul] at hy
  change y < B^(m+1) at hy
  have hz : z x y i < B^(m+1) := (z_le x y i).trans_lt hy
  have ha : Fixed.word x i ≤ B - 1 := Nat.le_sub_one_of_lt (Fixed.word_lt x i)
  change _ = Fixed.word (x % B^(i+1) * y) (i+(m+1))
  rw [word_row, Nat.add_sub_cancel, acc_eq]
  change _ / B^m / B = _
  rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
  refine (Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_)).symm
  calc Fixed.word x i * y + z x y i ≤ (B-1) * y + y :=
        Nat.add_le_add (Nat.mul_le_mul_right y ha) (z_le x y i)
    _ = B * y := by unfold B; omega
    _ < B * B^(m+1) := Nat.mul_lt_mul_of_pos_left hy (by positivity)

/-- No row has been accumulated before row zero. -/
theorem z_zero (x y : ℕ) : z x y 0 = 0 := by
  simp [z, Nat.mod_one]

/-- The row entering row `i + 1` is the partial product after row `i`, shifted by one more
word. -/
theorem word_z_succ (x y i j : ℕ) :
    Fixed.word (z x y (i+1)) j = Fixed.word (x % (2^32)^(i+1) * y) (i+(j+1)) := by
  change _ = Fixed.word (x % B^(i+1) * y) (i+(j+1))
  rw [word_row, word_eq]
  change x % B^(i+1) * y / B^(i+1) / B^j % B = _
  rw [pow_succ B i, ← Nat.div_div_eq_div_mul, ← pow_succ, shift, Nat.div_div_eq_div_mul,
    ← pow_succ']

/-- The register recurrence of the generated loop: word `j` of the next row is the low half
of column `j + 1`, and its last word is the high half of the last column. -/
theorem word_z_step {x y n : ℕ} (i : ℕ) {j : ℕ} (hy : y < 2^(32*n)) (hj : j < n) :
    Fixed.word (z x y (i+1)) j =
      if j+1 < n then acc x y i (j+1) % 2^32 else acc x y i (n-1) / 2^32 := by
  rw [word_z_succ]
  split
  · rw [acc_mod]
  · obtain rfl : n = j+1 := by omega
    rw [acc_top i hy (by omega)]

/-- The low half of column zero is the finished product word `i`. -/
theorem acc_zero_mod (x y i : ℕ) : acc x y i 0 % 2^32 = Fixed.word (x * y) i := by
  rw [acc_mod, Nat.add_zero, word_eq, word_eq, ← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_div_self (n := B^i), ← pow_succ]
  congr 1
  exact (Nat.mod_modEq x _).mul_right y

/-- After the last row the partial product is the full product. -/
theorem partial_last {x n : ℕ} (y : ℕ) (hx : x < 2^(32*n)) : x % (2^32)^n * y = x * y := by
  rw [Nat.mod_eq_of_lt (by rwa [← pow_mul])]

/-- Column `j` of the last row gives word `n - 1 + j` of the product. -/
theorem acc_last_mod {x n : ℕ} (y j : ℕ) (hx : x < 2^(32*n)) (hn : 0 < n) :
    acc x y (n-1) j % 2^32 = Fixed.word (x * y) (n-1+j) := by
  rw [acc_mod, Nat.sub_add_cancel hn, partial_last y hx]

/-- The high half of the last column of the last row is the top word of the product. -/
theorem acc_last_top {x y n : ℕ} (hx : x < 2^(32*n)) (hy : y < 2^(32*n)) (hn : 0 < n) :
    acc x y (n-1) (n-1) / 2^32 = Fixed.word (x * y) (n-1+n) := by
  rw [acc_top (n-1) hy hn, Nat.sub_add_cancel hn, partial_last y hx]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
