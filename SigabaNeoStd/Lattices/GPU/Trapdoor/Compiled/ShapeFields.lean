import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Format

/-! Reading a pair of consecutive 32-bit fields as a single aligned
64-bit word in a by-value runtime descriptor. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

set_option exponentiation.threshold 1536

theorem field64 (ns : List ℕ) (i x : ℕ)
    (lo : ns.getD i 0 = x) (hi : ns.getD (i+1) 0 = x/2^32) (hx : x < 2^64) :
    pack 32 ns / 2^(32*i) % 2^64 = x := by
  have a := pack_get 32 ns i
  have b := pack_get 32 ns (i+1)
  rw [lo] at a
  rw [hi,Nat.mul_add,Nat.mul_one,pow_add,← Nat.div_div_eq_div_mul] at b
  omega

namespace ShapeFields

variable {s : Shape}

theorem stride_lt (h : s.Valid) : s.stride*s.n < 2^60 := by
  have hlen := h.workSize
  rw [Nat.mul_assoc 2 s.stride s.n] at hlen
  omega

theorem stride_fits (h : s.Valid) : s.stride < 2^64 := by
  have le : s.stride ≤ s.stride*s.n := by simpa using Nat.mul_le_mul_left s.stride h.n_pos
  have := stride_lt h
  omega

theorem stride (h : s.Valid) : s.packed / 2^(8*72) % 2^64 = s.stride :=
  field64 s.fields 18 s.stride rfl rfl (stride_fits h)

theorem first_length (s : Shape) : s.m*s.n ≤ s.stride*s.n := by
  refine Nat.mul_le_mul_right _ ?_
  have le : s.dim ≤ s.components*s.dim := by
    simpa using Nat.mul_le_mul_right s.dim s.components_range.1
  exact le_trans (Nat.le_add_right s.m s.width) (le.trans (le_max_right ..))

end ShapeFields
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
