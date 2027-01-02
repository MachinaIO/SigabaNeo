import SigabaNeoStd.Lattices.GPU.Trapdoor.Planes

/-! Integer windows of the runtime digit initialisation and accumulation kernels. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Planes

/-- Mask the bits at offset `lo` in a signed value shifted left by `s`.
A left shift in the middle branch uses only the low 32 input bits. -/
def window (x : ℤ) (s lo bits : ℕ) : ℤ :=
  if lo + bits ≤ s then 0
  else if lo < s then (x % 2^32 * 2^(s-lo)) % 2^bits
  else (x / 2^(lo-s)) % 2^bits

theorem window_eq (x : ℤ) (s lo : ℕ) {bits : ℕ} (hb : bits ≤ 32) :
    window x s lo bits = x * 2^s / 2^lo % 2^bits := by
  have h (hl : lo ≤ s) : x * 2^s / 2^lo = x * 2^(s-lo) := by
    rw [show (2:ℤ)^s = 2^(s-lo) * 2^lo by rw [← pow_add, Nat.sub_add_cancel hl],
      ← mul_assoc, Int.mul_ediv_cancel _ (by positivity)]
  unfold window
  split_ifs with ha hc
  · rw [h (by omega)]
    exact (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right
      (pow_dvd_pow (2:ℤ) (show bits ≤ s-lo by omega)) _)).symm
  · rw [h hc.le]
    exact (((Int.mod_modEq _ _).of_dvd (pow_dvd_pow _ hb)).mul_right _).eq
  · rw [show (2:ℤ)^lo = 2^s * 2^(lo-s) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      ← Int.ediv_ediv_of_nonneg (by positivity), Int.mul_ediv_cancel _ (by positivity)]

end SigabaNeo.Lattices.GPU.Trapdoor.Planes
