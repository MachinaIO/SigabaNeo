import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-! Little-endian 32-bit words read and written by the fixed-point kernels. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Limbs

/-- The value of the `n` little-endian 32-bit words `w 0, …, w (n-1)`. -/
def pack (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, 2 ^ (32 * i) * w i

theorem pack_succ (w : ℕ → ℕ) (n : ℕ) : pack w (n + 1) = pack w n + 2 ^ (32 * n) * w n :=
  Finset.sum_range_succ _ _

theorem pack_congr {w v : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, w i = v i) : pack w n = pack v n :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

theorem pow_step (n : ℕ) : (2 : ℕ) ^ (32 * (n + 1)) = 2 ^ (32 * n) * 2 ^ 32 := by
  rw [← pow_add]
  rfl

theorem pack_lt {w : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, w i < 2 ^ 32) : pack w n < 2 ^ (32 * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hx := ih fun i hi ↦ h i (by omega)
    have hy : w n + 1 ≤ 2 ^ 32 := h n (by omega)
    rw [pack_succ, pow_step]
    calc pack w n + 2 ^ (32 * n) * w n < 2 ^ (32 * n) + 2 ^ (32 * n) * w n := by omega
      _ = 2 ^ (32 * n) * (w n + 1) := by ring
      _ ≤ 2 ^ (32 * n) * 2 ^ 32 := Nat.mul_le_mul_left _ hy

/-- Word `i` of a packed value is the word that was packed. -/
theorem word_pack {w : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, w i < 2 ^ 32) {i : ℕ} (hi : i < n) :
    Fixed.word (pack w n) i = w i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hx := pack_lt fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    rw [pack_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
      rw [← ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) hlt]
      unfold Fixed.word
      rw [show 32 * (i + 1 + d) = 32 * i + (32 + 32 * d) by ring, pow_add, pow_add, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity), Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · unfold Fixed.word
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]
      exact Nat.mod_eq_of_lt (h i (by omega))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Limbs
