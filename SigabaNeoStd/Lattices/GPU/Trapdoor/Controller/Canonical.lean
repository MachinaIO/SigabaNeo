import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Dot

/-! # Canonical public residues after a transform or matrix product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open Transform

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


namespace ProductBound
open Dot
variable {p a b : ℕ}

theorem add (hp : 0 < p) (lim : p < 2^64) (ha : a < p) (hb : b < p) :
    addMod64 a b p < p := by
  rw [addMod64_eq lim.le ha hb]
  exact Nat.mod_lt _ hp

/-- In particular the final reduction is canonical even when the input
words have no residue invariant. The accumulator wraps at 128 bits. -/
theorem loop_lt {u v : ℕ → ℕ} (hp : 0 < p) (lim : p < 2^64)
    (hx : ∀ i, u i < 2^64) (hy : ∀ i, v i < 2^64)
    (m B f i s w pd : ℕ) (hs : s < p) (hw : w < 2^128) :
    (loop p B u v m f i s w pd).1 < p ∧ (loop p B u v m f i s w pd).2 < 2^128 := by
  induction f generalizing i s w pd with
  | zero => exact ⟨hs,hw⟩
  | succ f ih =>
    rw [loop]
    split
    · split
      · apply ih _ _ _ _ _ hw
        apply add hp lim hs
        have bound : u i * v i < 2^128 := by
          have h := Nat.mul_lt_mul_of_lt_of_lt (hx i) (hy i)
          exact h
        rw [mulMod64,Barrett.reduce_eq hp bound]
        exact Nat.mod_lt _ hp
      · split
        · apply ih _ _ _ _ hs
          rw [wideMod_eq hp (Nat.mod_lt _ (by decide))]
          exact (Nat.mod_lt _ hp).trans (lim.trans (by decide))
        · exact ih _ _ _ _ hs (Nat.mod_lt _ (by decide))
    · exact ⟨hs,hw⟩

theorem slice_lt {m : ℕ} {x y : Fin m → ℕ} (hp : 0 < p) (lim : p < 2^64)
    (hx : ∀ i, x i < 2^64) (hy : ∀ i, y i < 2^64) (i : ℕ) :
    slice p x y i < p := by
  have h := loop_lt hp lim (gather_lt (by decide) hx) (gather_lt (by decide) hy)
    m (batch p) m i 0 0 0 hp (by decide)
  unfold slice flush
  split
  · rw [wideMod_eq hp h.2,Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans lim)]
    exact Nat.mod_lt _ hp
  · exact h.1

theorem product {m : ℕ} {x y : Fin m → ℕ} (hp : 0 < p) (lim : p < 2^64)
    (hx : ∀ i, x i < 2^64) (hy : ∀ i, y i < 2^64) :
    Dot.product p x y < p := by
  have part := slice_lt hp lim hx hy
  exact add hp lim (add hp lim (add hp lim (part 0) (part 1)) (part 2)) (part 3)

end ProductBound

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
