import SigabaNeoStd.Lattices.Trapdoor.MP12.Retry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The geometric envelope for scalar Gaussian draws

The distance to the center for a proposal in bucket j is at least jh,
where s/2 ≤ h ≤ s. The geometric factor therefore never clips a Gaussian
weight. The omitted tails start at distance 8s or more, uniformly in
the fractional center.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Geometric

variable {s c : ℝ} {h : ℕ}

structure Scale (s : ℝ) (h : ℕ) : Prop where
  width : 7 ≤ s
  lower : (h : ℝ) ≤ s
  upper : s ≤ 2 * h

theorem Scale.positive (p : Scale s h) : 0 < (h : ℝ) := by linarith [p.upper, p.width]

theorem Scale.ne (p : Scale s h) : NeZero h :=
  ⟨by have := p.positive; rintro rfl; norm_num at this⟩

def exponent (s c : ℝ) (z : ℤ) := ((z:ℝ) - c)^2 / s^2

def weight (s c : ℝ) (h : ℕ) (z : ℤ) := Real.exp (-Real.pi * exponent s c z) / (4 * h)

/-- The acceptance rate without the tail cutoff or rounding. -/
def rate (s c : ℝ) (h : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((scalarMass s c).toReal / (4 * h))

theorem rate_weight (p : Scale s h) (c : ℝ) (z : ℤ) :
    rate s c h * scalar p.width c z = ENNReal.ofReal (weight s c h z) := by
  have hp := p.positive
  rw [rate, weight, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos
    (by positivity), ENNReal.ofReal_toReal (scalar_finite p.width c).ne, div_eq_mul_inv,
    div_eq_mul_inv, mul_comm _ (scalar _ _ z), ← mul_assoc, scalar_weight]
  rfl

theorem mass_bounds (hs : 7 ≤ s) (c : ℝ) :
    999/1000*s ≤ (scalarMass s c).toReal ∧ (scalarMass s c).toReal ≤ 2*s := by
  have hb := scalar_band (ℓ := 0) (s := s) (by simpa [floorWidth, amp]) c
  have h1 := ENNReal.toReal_mono (scalar_finite hs c).ne hb.1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top (upper_lt_top 0))).ne hb.2
  have hs0 : 0 ≤ s := by linarith
  have he : ε 0 ≤ 1/1000 := by norm_num [ε]
  rw [pow_one, lower, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0,
    ENNReal.toReal_ofReal (by linarith)] at h1
  rw [pow_one, upper, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0,
    ENNReal.toReal_ofReal (by linarith [ε_pos 0])] at h2
  constructor <;> nlinarith

theorem rate_le (p : Scale s h) (c : ℝ) : rate s c h ≤ 1 := by
  have := p.positive
  rw [rate, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
    div_le_iff₀ (by positivity)]
  linarith [(mass_bounds p.width c).2, p.upper]

theorem rate_ge (p : Scale s h) (c : ℝ) : 249/1000 ≤ rate s c h := by
  have := p.positive
  have h1 : 249/1000 ≤ (scalarMass s c).toReal / (4*h) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(mass_bounds p.width c).1, p.lower]
  simpa [rate, ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal h1

theorem rate_half (p : Scale s h) (hp : s = 2 * h) (c : ℝ) :
    49/100 ≤ rate s c h := by
  have := p.positive
  have h1 : 49/100 ≤ (scalarMass s c).toReal / (4*h) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(mass_bounds p.width c).1]
  simpa [rate, ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal h1

theorem exponent_ge (p : Scale s h) {z : ℤ} {b : ℕ}
    (hb : (b : ℝ)*h ≤ |(z:ℝ)-c|) : (b:ℝ)^2 / 4 ≤ exponent s c z := by
  have hs : 0 < s := by linarith [p.width]
  have hi : (b : ℝ)*s ≤ 2 * |(z:ℝ)-c| := by
    linarith [mul_le_mul_of_nonneg_left p.upper (Nat.cast_nonneg b)]
  have ht := pow_le_pow_left₀ (by positivity) hi 2
  rw [exponent, le_div_iff₀ (by positivity)]
  rw [mul_pow, mul_pow, sq_abs] at ht
  linarith

theorem envelope {z : ℤ} {b : ℕ} (he : (b:ℝ)^2 / 4 ≤ exponent s c z) :
    2^b * Real.exp (-Real.pi * exponent s c z) ≤ 1 := by
  have ht : (b:ℝ) ≤ (b:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (n := 2) (by decide) b)
  have h2 : (2:ℝ)^b = Real.exp (b * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2, ← Real.exp_add, Real.exp_le_one_iff]
  have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
    (le_trans (by positivity : 0 ≤ (b:ℝ)^2/4) he)
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg b)]

def window (c : ℝ) (h : ℕ) := Finset.Ioc (⌊c⌋ - 16 * (h:ℤ)) (⌊c⌋ + 16 * (h:ℤ))

theorem card_window (c : ℝ) (h : ℕ) :
    ((window c h).card : ℝ≥0∞) = ENNReal.ofReal (32 * h) := by
  rw [window, Int.card_Ioc, show (⌊c⌋ + 16 * (h:ℤ) - (⌊c⌋ - 16 * (h:ℤ))).toNat = 32*h by omega,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
  norm_num

theorem tail {z : ℤ} (ht : 64 ≤ exponent s c z) :
    weight s c h z ≤ 1/2^200/(4*h) * Real.exp (-Real.pi * exponent (2*s) c z) := by
  have hc : exponent (2*s) c z = exponent s c z / 4 := by
    unfold exponent
    rw [mul_pow]
    ring
  have h2 : (2:ℝ)^200 = Real.exp (200 * Real.log 2) := by
    rw [show (200:ℝ) = ↑(200:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  have he : Real.exp (-Real.pi * exponent s c z) ≤
      1/2^200 * Real.exp (-Real.pi * exponent (2*s) c z) := by
    rw [hc, h2, one_div, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (by linarith : 0 ≤ exponent s c z), Real.log_two_lt_d9]
  rw [weight, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he (by positivity)

def error (s c : ℝ) (h : ℕ) (z : ℤ) : ℝ≥0∞ :=
  (if z ∈ window c h then ENNReal.ofReal (1/2^190/(4*h)) else 0) +
    ENNReal.ofReal (1/2^200/(4*h)) * rho (exponent (2*s) c z)

/-- A per-point deficit of at most `2^-190 / (4h)` on the window plus both tails. -/
theorem error_sum (p : Scale s h) (c : ℝ) :
    ∑' z, error s c h z ≤ 1/2^180 := by
  have hh := p.positive
  have hs : 0 < s := by linarith [p.width]
  have hm : scalarMass (2*s) c ≤ ENNReal.ofReal (4*s) := by
    have h2 : 7 ≤ 2*s := by linarith [p.width]
    rw [← ENNReal.toReal_le_toReal (scalar_finite h2 c).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    linarith [(mass_bounds h2 c).2]
  unfold error
  rw [tsum_add, ENNReal.tsum_mul_left, tsum_eq_sum (s := window c h)
    (fun z hz ↦ by simp [hz]), Finset.sum_ite_mem, Finset.inter_self,
    Finset.sum_const, nsmul_eq_mul, card_window]
  refine (add_le_add le_rfl (mul_le_mul_right hm _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hi : 32 * (h:ℝ) * (1/2^190/(4*h)) + 1/2^200/(4*h)*(4*s) ≤ 1/2^180 := by
    field_simp
    linarith [p.upper]
  simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal hi

end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
