import SigabaNeoStd.Lattices.GPU.Trapdoor.Parameters

/-! Bounds used for the runtime launch records. The maximum degree follows
from the existence of the scratch roots. It is not a profile selection. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Shape

set_option exponentiation.threshold 512

theorem Modulus.packed_lt (t : Modulus) (n : ℕ) : t.packed n < 256^40 := by
  rw [show (256:ℕ)^40 = 2^320 by decide]
  exact pack_lt 64 [t.p, t.psi, t.inv n, t.mu, t.mu / 2^64]

theorem Modulus.mu_lt (t : Modulus) : t.mu < 256^256 := by
  unfold mu Barrett.reciprocal
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)

namespace Shape

theorem components_range (s : Shape) : 1 ≤ s.components ∧ s.components ≤ 2 := by
  unfold components
  split <;> decide

theorem corrections_range (s : Shape) : 1 ≤ s.corrections ∧ s.corrections ≤ 2 := by
  unfold corrections
  split <;> decide

theorem limbs_range (s : Shape) : 1 ≤ 1+s.wideGram.toNat ∧ 1+s.wideGram.toNat ≤ 2 := by
  cases s.wideGram <;> decide

namespace Valid

variable {s : Shape}

theorem n_le (h : s.Valid) : s.n ≤ 2^25 := by
  obtain ⟨d,_,eq⟩ := h.degree
  rw [eq]
  by_cases e : d ≤ 25
  · exact Nat.pow_le_pow_right (by decide) e
  have dv := h.scratch.2.2.2.2.1
  rw [eq, ← Nat.pow_succ'] at dv
  have : (2:ℕ)^27 ∣ aux-1 := (pow_dvd_pow 2 (by omega : 27 ≤ d+1)).trans dv
  exact (show ¬(2:ℕ)^27 ∣ aux-1 by decide) this |>.elim

theorem width_le (h : s.Valid) : s.width ≤ 4096 := Nat.mul_le_mul h.towers.2 h.digits.2

theorem cells_range (h : s.Valid) : 0 < s.cells ∧ s.cells ≤ 2^37 :=
  ⟨Nat.mul_pos h.width_pos h.n_pos,le_trans (Nat.mul_le_mul h.width_le h.n_le) (by decide)⟩

theorem m_range (h : s.Valid) : 0 < s.m ∧ s.m < 2^32 := by
  exact ⟨h.sampling.columns,lt_of_le_of_lt (Nat.le_add_right s.m s.width) h.dim⟩

theorem dim_pos (h : s.Valid) : 0 < s.dim := Nat.add_pos_left h.m_range.1 _

theorem coords_range (h : s.Valid) : 0 < s.coords ∧ s.coords < 2^61 :=
  ⟨Nat.mul_pos h.dim_pos h.n_pos,lt_of_le_of_lt (Nat.mul_le_mul h.dim.le h.n_le) (by decide)⟩

theorem temp_range (h : s.Valid) : 0 < s.m*s.cells ∧ s.m*s.cells < 2^61 := by
  have hs := h.keySize
  unfold keyBytes bound at hs
  have hm : s.m * s.cells ≤ s.cells * s.dim := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  exact ⟨Nat.mul_pos h.m_range.1 h.cells_range.1, by omega⟩

theorem tiles_range (h : s.Valid) : 0 < s.tiles ∧ s.tiles < 2^31 := by
  have := h.cells_range
  unfold tiles
  omega

theorem rounds_lt (h : s.Valid) : s.sampling.refinements < 2^32 :=
  h.sampling.vals _ (by simp [Sampling.fields])

theorem proposals_lt (h : s.Valid) : s.sampling.proposals < 2^32 :=
  h.sampling.vals _ (by simp [Sampling.fields])

theorem draws_fit (h : s.Valid) : s.drawBytes + s.workBytes < 2^64 := by
  have hs := h.workSize
  rw [Nat.mul_assoc 2 s.stride, Nat.mul_assoc 2 planes] at hs
  unfold drawBytes drawStatus v workBytes comparison partialSum
  omega

theorem target_fit (h : s.Valid) : s.targetBytes < 2^64 := by
  have := Nat.mul_le_mul h.towers.2 h.n_le
  unfold targetBytes
  rw [Nat.mul_assoc]
  omega

theorem out_fit (h : s.Valid) : s.outBytes < 2^64 := by
  have := Nat.mul_le_mul h.dim.le h.n_le
  unfold outBytes outStatus coords
  omega

end Valid
end Shape
end SigabaNeo.Lattices.GPU.Trapdoor
