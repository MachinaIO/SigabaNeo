import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Scalar
import SigabaNeoStd.Lattices.GPU.Trapdoor.Scripts

/-!
# Parameters of the four scalar draws

The descriptor contains only public divisors and weights. Its
128-bit center numerator is supplied by the enclosing circuit.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Geometric Double SigabaNeo.Lattices.Trapdoor.MP12

variable {b n i : ℕ}

def whiteShape (b : ℕ) : Shape := .white (gLog b+18)
def extraShape (b : ℕ) : Shape := .gadget 1 1 1 (gLog b)
def liftShape (b n : ℕ) : Shape := .gadget 2013265921 (normAt b n) 1 (gLog b)
def digitShape (b i : ℕ) : Shape :=
  .gadget (normAt b (i+1)) (normAt b (i+1)) (normAt b i) (gLog b)

theorem white_ready (hb : 2 ≤ b) : Ready (Source.white b) (whiteShape b) 0 := by
  refine ⟨Nat.one_pos, by decide, by simp, ?_, PTX.white_supported hb⟩
  intro z
  change Argument.white z.natAbs (2^gLog b * 2^18) =
    Argument.white (z*(1:ℕ)-0).natAbs (2^(gLog b + 18))
  simp [pow_add]

theorem extra_ready (hb : 2 ≤ b) : Ready (Source.extra b) (extraShape b) 0 := by
  refine ⟨Nat.one_pos, by decide, by simp, ?_, PTX.extra_supported hb⟩
  intro z
  simp only [extraShape, Shape.divisor, Nat.cast_one, mul_one, sub_zero]
  rfl

variable (pr : Radix 2013265921 b n (Profile.G b) 0)

theorem lift_ready (v : ZMod 2013265921) :
    Ready (Source.lift pr v) (liftShape b n) (-(v.val:ℤ)) := by
  refine ⟨Nat.succ_pos _, ?_, ?_, ?_, PTX.lift_supported pr v⟩
  · have := v.val_lt
    rw [abs_lt]
    omega
  · rw [Radix.liftCenter, ← Int.cast_natCast (R := ℝ) v.val, ← Int.cast_neg]
    exact floor_center _ _
  · intro z
    have e : z * ((liftShape b n).divisor:ℤ) - -(v.val:ℤ) = Radix.liftTarget v z := by
      rw [Radix.liftTarget, liftShape, Shape.divisor]
      ring
    rw [e]
    rfl

theorem digit_ready (hi : i < n) (x : ℤ)
    (hx : |(x:ℝ)| ≤ 32 * Profile.G b * Real.sqrt (Digits.norm b (i+1))) :
    Ready (Source.digit b i x pr.base ((Nat.pow_le_pow_right
      (by have := pr.base; omega : 0 < b) hi).trans_lt pr.minimal)) (digitShape b i)
      (x * (b:ℤ)^(i+1)) := by
  have hw := (Nat.pow_le_pow_right (show 0 < b from by have := pr.base; omega) hi).trans_lt pr.minimal
  refine ⟨normAt_pos b (i+1), (digit_widths pr.base i x hw hx).2.trans (by norm_num),
    ?_, fun _ ↦ rfl, PTX.digit_supported pr hi x⟩
  rw [Digits.center, ← normAt_eq, ← floor_center]
  push_cast
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
