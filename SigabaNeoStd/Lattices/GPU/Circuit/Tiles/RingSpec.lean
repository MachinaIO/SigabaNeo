import SigabaNeoStd.Lattices.RingBoxes
import SigabaNeoStd.Lattices.Homomorphic.BinaryDigits

namespace SigabaNeo.Lattices.GPU.Tiles
open Cslib

/-- Public dimensions for the ExpLUT opcodes. The coefficient width is
independent of machine word size. -/
structure RingSpec where
  k : ℕ
  degree : ℕ
  two : 2 ≤ k
  pos : 0 < degree

namespace RingSpec
variable (d : RingSpec)

def q := 2^d.k - 1

theorem power : 4 ≤ 2^d.k := Nat.pow_le_pow_right (by decide : 0 < 2) d.two
theorem lower : 3 ≤ d.q := by unfold q; have := d.power; omega
theorem upper : d.q < 2^d.k := by unfold q; have := d.power; omega
theorem radix : 2^d.k = d.q+1 := by unfold q; have := d.power; omega
theorem positive : 0 < d.k := by have := d.two; omega

instance : NeZero d.q := ⟨by have := d.lower; omega⟩
instance degree_ne_zero : NeZero d.degree := ⟨d.pos.ne'⟩

abbrev Scalar := ZMod d.q
abbrev Poly := Negacyclic d.Scalar d.degree

def width := (d.k+15)/16
def tiles := (d.width+255)/256
def calls := d.degree * (d.degree * (d.width * d.tiles))

theorem width_bound (x : d.Scalar) : x.val < 65536^d.width := by
  change x.val < (2^16)^d.width
  rw [← pow_mul]
  exact (x.val_lt.trans d.upper).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem locate (j : Fin d.width) : j.val/256 < d.tiles := by unfold tiles; omega

end RingSpec
end SigabaNeo.Lattices.GPU.Tiles
