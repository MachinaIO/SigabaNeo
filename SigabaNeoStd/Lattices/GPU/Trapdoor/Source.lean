import SigabaNeoStd.Lattices.GPU.Trapdoor.Argument
import SigabaNeoStd.Lattices.GPU.Trapdoor.Prefix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Mass
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Scalar arguments of the CUDA sampler

Each call site records its integer numerator and factored denominator.
The same argument supplies the fast prefix test and the exact Q32.224
comparison on a tie. The power-of-two bucket is small enough to decode
from at most two proposal words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

set_option exponentiation.threshold 512

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Argument

def numerator : Argument → ℕ
  | .white d _ | .gadget d _ _ _ => d*d

def denominator : Argument → ℕ
  | .white _ w => w*w
  | .gadget _ a b w => (a*b)*(w*w)

def quotient (x : Argument) : ℕ := min (64 * 2^224) (2^224 * x.numerator / x.denominator)

theorem value_eq (x : Argument) : x.value = (x.numerator:ℝ) / x.denominator := by
  cases x <;> simp only [value, numerator, denominator, Nat.cast_mul, _root_.sq,
    div_eq_mul_inv, mul_inv_rev] <;> ring

theorem cutoff_eq (x : Argument) (i : ℕ) :
    cutoff piUp x.quotient i = cutoff piUp ⌊2^224 * x.value⌋₊ i := by
  have he : ⌊2^224 * x.value⌋₊ = 2^224 * x.numerator / x.denominator := by
    rw [value_eq, ← mul_div_assoc, ← Nat.floor_div_eq_div (K := ℝ)]
    norm_num
  rw [he, quotient]
  generalize 2^224 * x.numerator / x.denominator = r
  rcases le_total r (64 * 2^224) with hl | hl
  · rw [min_eq_right hl]
  · rw [min_eq_left hl, cutoff, cutoff, ite_eq_left le_rfl, ite_eq_left hl]

end Argument

namespace Geometric

structure Source (s c : ℝ) (h : ℕ) where
  arg : ℤ → Argument
  denom : ∀ z, 0 < (arg z).denominator ∧ (arg z).denominator ≤ 2^326
  exact : ∀ z, (arg z).value = exponent s c z
  power : ∃ k ≤ 64, h = 2^k

namespace Source

variable {s c : ℝ} {h : ℕ}

def data (f : Source s c h) (z : ℤ) := (f.arg z).data

theorem valid (f : Source s c h) (z : ℤ) : (f.arg z).valid := by
  have hp := (f.denom z).1
  cases e : f.arg z with
  | white => trivial
  | gadget =>
    rw [e] at hp
    exact Nat.pos_of_mul_pos_right hp |> fun h ↦
      ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

theorem numerator_lt (f : Source s c h) (p : Scale s h) (z : ℤ)
    (hb : offset ⌊c⌋ z / h < 16) : (f.arg z).numerator < 2^384 := by
  have hs : 0 < s := by linarith [p.width]
  have := p.ne
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos h)] at hb
  have hm : |(z:ℝ)-c| ≤ 16*s := by
    refine (offset_lt c z).trans (le_trans ?_ (mul_le_mul_of_nonneg_left p.lower (by norm_num)))
    exact_mod_cast (show offset ⌊c⌋ z + 1 ≤ 16*h from hb)
  have hu : (f.arg z).value ≤ 256 := by
    rw [f.exact, exponent, div_le_iff₀ (by positivity)]
    nlinarith [sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2]
  have hd : (0:ℝ) < (f.arg z).denominator := by exact_mod_cast (f.denom z).1
  rw [Argument.value_eq, div_le_iff₀ hd] at hu
  have hv : (f.arg z).numerator ≤ 256 * (f.arg z).denominator := by exact_mod_cast hu
  exact hv.trans_lt ((Nat.mul_le_mul_left _ (f.denom z).2).trans_lt (by decide))

theorem checked (f : Source s c h) (p : Scale s h) (z : ℤ) (hb : offset ⌊c⌋ z / h < 16) :
    ScalarFilter (offset ⌊c⌋ z / h) (exponent s c z) (f.data z) := by
  have he := (f.arg z).enclosure (f.valid z)
  rw [f.exact] at he
  let i := offset ⌊c⌋ z / h
  refine ⟨he.nonneg, he.lower.2, he.upper.1, he.narrow, fun hu ↦
    ((f.arg z).steps (f.valid z) hu).1, hb, ?_, fun hu ↦
    ((f.arg z).steps (f.valid z) hu).2 _⟩
  exact envelope (exponent_ge p (b := i) (z := z)
    ((show (i:ℝ)*h ≤ (offset ⌊c⌋ z : ℝ) by exact_mod_cast Nat.div_mul_le_self _ _).trans
      (offset_le c z)))

theorem cutoff (f : Source s c h) (z : ℤ) :
    Trapdoor.cutoff piUp (f.arg z).quotient (offset ⌊c⌋ z / h) = threshold s c h z := by
  rw [Argument.cutoff_eq, f.exact, threshold]

end Source
end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
