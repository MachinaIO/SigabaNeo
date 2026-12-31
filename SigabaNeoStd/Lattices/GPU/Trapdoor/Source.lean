import SigabaNeoStd.Lattices.GPU.Trapdoor.Argument
import SigabaNeoStd.Lattices.GPU.Trapdoor.Prefix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Widths
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Scalar arguments of the CUDA sampler

Each call site records its integer numerator and factored denominator.
The same argument supplies the fast prefix test and the exact Q32.224
comparison on a tie. The power-of-two bucket is small enough to decode
from at most two proposal words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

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
  denom : ∀ z, 0 < (arg z).denominator ∧ (arg z).denominator ≤ 2^194
  exact : ∀ z, (arg z).value = exponent s c z
  power : ∃ k ≤ 64, h = 2^k

namespace Source

variable {s c : ℝ} {h b n : ℕ}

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
    (hb : offset ⌊c⌋ z / h < 16) : (f.arg z).numerator < 2^256 := by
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

private theorem product_bound {a d b : ℕ} (ha : 0 < a) (hd : 0 < d)
    (ha' : a ≤ 2^63) (hd' : d ≤ 2^63) :
    0 < (a*d) * (2^gLog b * 2^gLog b) ∧ (a*d) * (2^gLog b * 2^gLog b) ≤ 2^194 := by
  have hg : 2^gLog b ≤ 2^34 := Nat.pow_le_pow_right (by decide) (gLog_le b)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul ha' hd') (Nat.mul_le_mul hg hg)
  exact ⟨by positivity, h₁⟩

private theorem castG (b : ℕ) : ((2^gLog b : ℕ) : ℝ) = Profile.G b := by
  simp [gLog, Profile.G]

def white (b : ℕ) : Source (Profile.S b) 0 (whiteHalf b) where
  arg z := .white z.natAbs (2^gLog b * 2^18)
  denom z := by
    have hg : 2^gLog b * 2^18 ≤ 2^52 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (gLog_le b))
    simp only [Argument.denominator]
    exact ⟨by positivity, (Nat.mul_le_mul hg hg).trans (by decide)⟩
  exact z := by
    rw [Argument.value, Nat.cast_mul, castG, Nat.cast_natAbs, Int.cast_abs,
      div_pow, sq_abs, exponent, sub_zero, Profile.S]
    norm_num
  power := by
    refine ⟨Nat.clog 2 (min b 2013265921) + 2 + 18, by have := log_le b; omega, ?_⟩
    rw [whiteHalf_eq, gadgetHalf_eq, ← pow_add]

def extra (b : ℕ) : Source (Profile.G b) 0 (gadgetHalf b) where
  arg z := .gadget z.natAbs 1 1 (2^gLog b)
  denom _ := product_bound (b := b) (a := 1) (d := 1) (by decide) (by decide) (by decide) (by decide)
  exact z := by
    rw [Argument.value, castG, Nat.cast_natAbs, Int.cast_abs, div_pow, sq_abs, exponent, sub_zero]
    norm_num
  power := ⟨_, by have := log_le b; omega, gadgetHalf_eq b⟩

def lift (pr : Radix 2013265921 b n (Profile.G b) 0) (v : ZMod 2013265921) :
    Source (Radix.liftWidth 2013265921 b n (Profile.G b)) (Radix.liftCenter v) (liftHalf b n) where
  arg z := .gadget (Radix.liftTarget v z).natAbs (normAt b n) 1 (2^gLog b)
  denom _ := product_bound (b := b) (d := 1) (normAt_pos b n) (by decide)
    (normAt_lt pr.base pr.minimal).le (by decide)
  exact z := by
    rw [Argument.value, castG, normAt_eq, Nat.cast_natAbs, Int.cast_abs, div_pow, sq_abs,
      exponent, Radix.liftWidth, div_pow, mul_pow, Real.sq_sqrt (Digits.norm_pos b n).le,
      Radix.liftCenter, Radix.liftTarget]
    push_cast
    have hn := Digits.norm_pos b n
    have hg := pr.g_pos
    field_simp
    ring
  power := by
    obtain ⟨m, hm⟩ := liftHalf_pow pr
    obtain ⟨k, e, -⟩ := liftGo_spec (normAt b n) 32 0 (2 ^ gLog b)
      (lt_of_lt_of_le (by norm_num : 2013265921 * 2013265921 < 1 * 4^(0+32))
        (Nat.mul_le_mul_right _ (normAt_pos b n)))
    have hl : 2^m ≤ 2^gLog b := by rw [← hm, liftHalf, e]; exact Nat.div_le_self _ _
    have hlog := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
    unfold gLog at hlog
    exact ⟨m, by have := log_le b; omega, hm⟩

def digit (b i : ℕ) (x : ℤ) (hb : 2 ≤ b) (hi : b^(i+1) < 2013265921) :
    Source (Digits.width b (Profile.G b) i) (Digits.center b i x) (digitHalf b) where
  arg z := .gadget (z * normAt b (i+1) - x * (b:ℤ)^(i+1)).natAbs
    (normAt b (i+1)) (normAt b i) (2^gLog b)
  denom _ := product_bound (b := b) (normAt_pos b (i+1)) (normAt_pos b i)
    (normAt_lt hb hi).le (normAt_lt hb ((Nat.pow_le_pow_right (by omega : 0 < b)
      (Nat.le_succ i)).trans_lt hi)).le
  exact z := by
    rw [Argument.value, castG, normAt_eq, normAt_eq, Nat.cast_natAbs, Int.cast_abs,
      div_pow, sq_abs, exponent, Digits.width_sq, Digits.center]
    push_cast
    rw [normAt_eq]
    have hn := Digits.norm_pos b (i+1)
    have hp := Digits.norm_pos b i
    have hg : 0 < Profile.G b := by unfold Profile.G; positivity
    field_simp
  power := by
    unfold digitHalf
    split
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

end Source
end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
