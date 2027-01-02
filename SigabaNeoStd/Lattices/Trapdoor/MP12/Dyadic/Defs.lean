import SigabaNeoStd.Lattices.Trapdoor.MP12.Comparison

/-!
# A finite Gaussian sampler from uniform bits

The proposal is a uniform sign and a uniform magnitude below a power of two.
The high bits of the magnitude select the argument of an approximate Bernoulli
test for `exp (-t^2)`. One proposal is accepted if X independent tests succeed,
which gives the Gaussian weight of parameter `width X`. A bounded number of
proposals is made and the output is zero after exhaustion.

This file fixes the definitions. The distribution theorem is in the parent module.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open scoped ENNReal
open Cslib.Probability
noncomputable section

/-- The number of magnitude bits. -/
def B (X : ℕ) : ℕ := X*X + 2*X

/-- The number of arguments of the test. These are the high `2*X` magnitude bits. -/
def L (X : ℕ) : ℕ := 2^(2*X)

/-- The number of magnitudes. -/
def W (X : ℕ) : ℕ := 2^(B X)

/-- The Gaussian parameter of the output, in the convention of `MP12.scalar`. -/
def width (X : ℕ) : ℝ := (W X : ℝ) * Real.sqrt (Real.pi / (X : ℝ))

/-- The number of proposals. -/
def retries (X : ℕ) : ℕ := 8*X*X

theorem W_pos (X : ℕ) : 0 < W X := Nat.pow_pos (by norm_num)
theorem L_pos (X : ℕ) : 0 < L X := Nat.pow_pos (by norm_num)

instance (X : ℕ) : NeZero (W X) := ⟨(W_pos X).ne'⟩

/-- The magnitude splits into `X*X` low bits and the test argument. -/
theorem W_eq (X : ℕ) : W X = 2^(X*X) * L X := by
  rw [W, L, B, pow_add]

/-- The test argument of a magnitude. -/
def high (X m : ℕ) : ℕ := m / 2^(X*X)

theorem high_lt {X m : ℕ} (h : m < W X) : high X m < L X := by
  rw [high]
  exact Nat.div_lt_of_lt_mul (by rwa [W_eq] at h)

/-- The proposed integer. A true sign means a negative value, so zero occurs once. -/
def point (sign : Bool) (m : ℕ) : ℤ := if sign then -1 - (m : ℤ) else (m : ℤ)

/-- The conjunction of `count` independent tests at the argument `v`. -/
def allTests (test : ℕ → PMF Bool) (v : ℕ) : ℕ → PMF Bool
  | 0 => PMF.pure true
  | count+1 => (test v).bind fun b ↦ (allTests test v count).bind fun c ↦ PMF.pure (b && c)

/-- One proposal. The value is returned if all X tests at its high bits succeed. -/
def attempt (X : ℕ) (test : ℕ → PMF Bool) : PMF (Option ℤ) :=
  (PMF.uniformOfFintype Bool).bind fun sign ↦
    (PMF.uniformOfFintype (Fin (W X))).bind fun m ↦
      (allTests test (high X m) X).bind fun ok ↦
        PMF.pure (if ok then some (point sign m) else none)

/-- The first accepted proposal among `n`, and zero if there is none. -/
def draw (X : ℕ) (test : ℕ → PMF Bool) : ℕ → PMF ℤ
  | 0 => PMF.pure 0
  | n+1 => (attempt X test).bind fun o ↦
      match o with
      | some z => PMF.pure z
      | none => draw X test n

/-- The accuracy required of the test at every argument. -/
def Accurate (X : ℕ) (test : ℕ → PMF Bool) : Prop :=
  ∀ v < L X, |(test v true).toReal - Real.exp (-((v : ℝ) / (L X : ℝ))^2)| ≤ 8 / (2 : ℝ)^(2*X)

theorem inv_le_sqrt {X : ℕ} (hX : 1 ≤ X) : 1 / (X : ℝ) ≤ Real.sqrt (Real.pi / (X : ℝ)) := by
  have h : (1 : ℝ) ≤ X := by exact_mod_cast hX
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, one_pow, pow_two, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]

/-- A lower bound on the width in terms of the tape precision. -/
theorem pow_le_width {X : ℕ} (hX : 1 ≤ X) : (2 : ℝ)^(X * X + X) ≤ width X := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hw : (2 : ℝ)^(X * X + X) * X ≤ W X := by
    have h : 2^(X * X + X) * X ≤ W X := by
      calc
        _ ≤ 2^(X * X + X) * 2^X := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = W X := by rw [← pow_add, W, B, show X * X + X + X = X * X + 2 * X by omega]
    exact_mod_cast h
  calc
    _ = (2 : ℝ)^(X * X + X) * X * (1 / X) := by field_simp
    _ ≤ width X := mul_le_mul hw (inv_le_sqrt hX) (by positivity) (by positivity)

theorem width_ge (X : ℕ) (hX : 224 ≤ X) : 7 ≤ width X := by
  calc
    (7 : ℝ) ≤ 2^3 := by norm_num
    _ ≤ (2 : ℝ)^(X * X + X) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ width X := pow_le_width (by omega)

end
end SigabaNeo.Lattices.Trapdoor.MP12.Dyadic
