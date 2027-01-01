import SigabaNeoStd.Lattices.Trapdoor.MP12.Gram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Profile.Row

/-!
# The Gram row bound of a generated trapdoor

`rowBound X` is the largest absolute row sum of the integer Gram matrix `Xᵀ X`. For the
coefficient matrix `(T; I)` of a generated key the upper block has entries of size at most
`η` and the lower block is the identity, so every row sum is at most
`1 + m N η² (w N)`. With the constants of the CUDA profile this is below `2^35`.

`correction_bound` bounds the coordinates of `X z` for a gadget sample `z` whose
coordinates are bounded by `64 G`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open SigabaNeo.Lattices.Trapdoor.MP12 Matrix Cslib
open scoped Matrix SigabaNeo.Lattices.GPU.Trapdoor.Profile

variable {b w : ℕ} {a : Profile.Public w} {t : Profile.Secret w}

theorem coordinates_le (h : Profile.Generated b a t) : flatRows (Fin w) 1024 ≤ 2^16 := by
  have := h.digits
  simp only [flatRows, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The Gram row bound of a generated key in the CUDA profile. -/
theorem rowBound_le (h : Profile.Generated b a t) : rowBound (flatFin (rowX t)) ≤ 2^35 := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  refine (rowBound_general t ht).trans ?_
  have := h.digits
  omega

/-- The trapdoor moves a bounded gadget sample by a bounded amount in every coordinate. -/
theorem correction_bound (h : Profile.Generated b a t) {z : ZV (flatRows (Fin w) 1024)}
    (hz : ∀ j, |(z j : ℝ)| ≤ 64 * Profile.G b)
    (i : Fin (flatRows (Fin 136 ⊕ Fin w) 1024)) :
    |((flatFin (rowX t) *ᵥ z) i : ℝ)| ≤ 2 * w * 1024 * 64 * Profile.G b := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  have hG : 0 ≤ Profile.G b := by
    unfold Profile.G
    positivity
  have e := row_correction_bound t ht (by norm_num) (B := 64 * Profile.G b)
    (by positivity) hz i
  simpa only [Nat.cast_ofNat, ← mul_assoc] using e

end SigabaNeo.Lattices.GPU.Trapdoor
