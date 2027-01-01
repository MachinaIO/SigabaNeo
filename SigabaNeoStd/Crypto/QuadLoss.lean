import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A quadratic loss in reductions

A reduction whose machines cost at most `C · a²`, where `a` is the cost of the adversary (at least
`1`), turns `k`-bit hardness with `2^k ≥ 2^(2λ+6) · C` into `λ` bits: if the advantage `g` is at
most a statistical term `s` (with `4 · 2^λ · s² ≤ 1`) plus three advantages `dᵢ` of the
reductions, each with `2^k dᵢ² ≤ C a²`, then `2^λ g² ≤ a` (`quad_loss`). When `a ≥ 2^λ` this is
trivial; otherwise the quadratic cost loses only a factor `a < 2^λ`.

A reduction whose machines cost at most `C · a` loses no factor in `λ`: with `2^k ≥ 36 · 2^λ · C`
and each `2^k dᵢ² ≤ C a`, again `2^λ g² ≤ a` (`lin_loss`).
-/

namespace SigabaNeo

/-- **The quadratic loss.** -/
theorem quad_loss (P Q C a s d₁ d₂ d₃ g : ℝ) (hP : 0 < P) (hQ : 64 * P ^ 2 * C ≤ Q)
    (hC : 0 < C) (ha : 1 ≤ a) (hs : 4 * P * s ^ 2 ≤ 1) (hs0 : 0 ≤ s)
    (h₁ : Q * d₁ ^ 2 ≤ C * a ^ 2) (h₂ : Q * d₂ ^ 2 ≤ C * a ^ 2) (h₃ : Q * d₃ ^ 2 ≤ C * a ^ 2)
    (hg : |g| ≤ s + |d₁| + |d₂| + |d₃|) (hg1 : g ^ 2 ≤ 1) : P * g ^ 2 ≤ a := by
  by_cases haP : P ≤ a
  · nlinarith
  · rw [not_le] at haP
    -- each advantage is at most `a / (8 P)`
    have hd : ∀ d : ℝ, Q * d ^ 2 ≤ C * a ^ 2 → |d| ≤ a / (8 * P) := by
      intro d hd
      have hQpos : 0 ≤ Q := le_trans (by positivity) hQ
      have h8 : 0 < 8 * P := by positivity
      have hsq : d ^ 2 ≤ (a / (8 * P)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have : 64 * P ^ 2 * C * d ^ 2 ≤ Q * d ^ 2 := by nlinarith [sq_nonneg d]
        nlinarith [sq_nonneg d, sq_nonneg a]
      exact abs_le_of_sq_le_sq' hsq (by positivity) |> fun h => abs_le.mpr h
    have e₁ := hd d₁ h₁
    have e₂ := hd d₂ h₂
    have e₃ := hd d₃ h₃
    have hD : |g| ≤ s + 3 * (a / (8 * P)) := by linarith
    have hg0 : 0 ≤ |g| := abs_nonneg g
    have hsq : g ^ 2 ≤ (s + 3 * (a / (8 * P))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ hg0 hD 2
    have hx : 0 ≤ a / (8 * P) := by positivity
    have hbound : (s + 3 * (a / (8 * P))) ^ 2 ≤ 2 * s ^ 2 + 18 * (a / (8 * P)) ^ 2 := by
      nlinarith [sq_nonneg (s - 3 * (a / (8 * P)))]
    have h2 : P * (2 * s ^ 2) ≤ 1 / 2 := by nlinarith
    have h3 : P * (18 * (a / (8 * P)) ^ 2) ≤ 9 * a / 32 := by
      have : P * (18 * (a / (8 * P)) ^ 2) = 9 * a ^ 2 / (32 * P) := by
        field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith

/-- **The linear loss.** -/
theorem lin_loss (P Q C a s d₁ d₂ d₃ g : ℝ) (hP : 0 < P) (hQ : 36 * P * C ≤ Q)
    (hC : 0 < C) (ha : 1 ≤ a) (hs : 4 * P * s ^ 2 ≤ 1) (hs0 : 0 ≤ s)
    (h₁ : Q * d₁ ^ 2 ≤ C * a) (h₂ : Q * d₂ ^ 2 ≤ C * a) (h₃ : Q * d₃ ^ 2 ≤ C * a)
    (hg : |g| ≤ s + |d₁| + |d₂| + |d₃|) : P * g ^ 2 ≤ a := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  -- `P dᵢ² ≤ a / 36`
  have hd : ∀ d : ℝ, Q * d ^ 2 ≤ C * a → P * d ^ 2 ≤ a / 36 := by
    intro d hd
    have h1 : 36 * P * C * d ^ 2 ≤ Q * d ^ 2 := by nlinarith [sq_nonneg d]
    have h2 : 36 * P * C * d ^ 2 ≤ C * a := h1.trans hd
    have h3 : C * (36 * P * d ^ 2) ≤ C * a := by linarith
    have := le_of_mul_le_mul_left h3 hC
    linarith
  have e₁ := hd d₁ h₁
  have e₂ := hd d₂ h₂
  have e₃ := hd d₃ h₃
  have hg0 : 0 ≤ |g| := abs_nonneg g
  have hsq : g ^ 2 ≤ (s + |d₁| + |d₂| + |d₃|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ hg0 hg 2
  have hb : (s + |d₁| + |d₂| + |d₃|) ^ 2 ≤ 2 * s ^ 2 + 6 * (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := by
    have a1 := sq_abs d₁; have a2 := sq_abs d₂; have a3 := sq_abs d₃
    nlinarith [sq_nonneg (s - |d₁| - |d₂| - |d₃|), sq_nonneg (|d₁| - |d₂|), sq_nonneg (|d₂| - |d₃|),
      sq_nonneg (|d₁| - |d₃|)]
  have : P * g ^ 2 ≤ P * (2 * s ^ 2 + 6 * (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hsq.trans hb) hP.le
  nlinarith

/-! ### Statistical error bounds -/

open scoped ENNReal

theorem loss_small {s : ℝ≥0∞} {κ : ℕ} (hκ : 2 ≤ κ) (h : s ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹) :
    4 * (2 : ℝ) ^ κ * s.toReal ^ 2 ≤ 1 := by
  have hne : ((2 : ℝ≥0∞) ^ κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have hr : s.toReal ≤ ((2 : ℝ) ^ κ)⁻¹ := by
    have := ENNReal.toReal_mono hne h
    simpa [ENNReal.toReal_inv] using this
  have h0 : 0 ≤ s.toReal := ENNReal.toReal_nonneg
  have hp : (0 : ℝ) < 2 ^ κ := by positivity
  have h4 : (4 : ℝ) ≤ 2 ^ κ := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hsq : s.toReal ^ 2 ≤ ((2 : ℝ) ^ κ)⁻¹ ^ 2 := pow_le_pow_left₀ h0 hr 2
  calc 4 * (2 : ℝ) ^ κ * s.toReal ^ 2 ≤ 4 * 2 ^ κ * ((2 : ℝ) ^ κ)⁻¹ ^ 2 := by gcongr
    _ = 4 * ((2 : ℝ) ^ κ)⁻¹ := by field_simp
    _ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; exact h4

/-- A bound on the square of a sum of three statistical errors. -/
theorem loss_small_add3 {s t u : ℝ≥0∞} {κ : ℕ} (hκ : 6 ≤ κ) (hs : s ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹)
    (ht : t ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹) (hu : u ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹) :
    4 * (2 : ℝ) ^ κ * (s + t + u).toReal ^ 2 ≤ 1 := by
  have hne : ((2 : ℝ≥0∞) ^ κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have hr : ∀ {v : ℝ≥0∞}, v ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ → v.toReal ≤ ((2 : ℝ) ^ κ)⁻¹ := fun hv => by
    have := ENNReal.toReal_mono hne hv
    simpa [ENNReal.toReal_inv] using this
  have hs' := ne_top_of_le_ne_top hne hs
  have ht' := ne_top_of_le_ne_top hne ht
  have hu' := ne_top_of_le_ne_top hne hu
  have hstu : (s + t + u).toReal ≤ 3 * ((2 : ℝ) ^ κ)⁻¹ := by
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hs', ht'⟩) hu', ENNReal.toReal_add hs' ht']
    linarith [hr hs, hr ht, hr hu]
  have h0 : 0 ≤ (s + t + u).toReal := ENNReal.toReal_nonneg
  have hp : (0 : ℝ) < 2 ^ κ := by positivity
  have h64 : (36 : ℝ) ≤ 2 ^ κ := by
    calc (36 : ℝ) ≤ 2 ^ 6 := by norm_num
      _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hsq : (s + t + u).toReal ^ 2 ≤ (3 * ((2 : ℝ) ^ κ)⁻¹) ^ 2 := pow_le_pow_left₀ h0 hstu 2
  calc 4 * (2 : ℝ) ^ κ * (s + t + u).toReal ^ 2 ≤ 4 * 2 ^ κ * (3 * ((2 : ℝ) ^ κ)⁻¹) ^ 2 := by
        gcongr
    _ = 36 * ((2 : ℝ) ^ κ)⁻¹ := by field_simp; ring
    _ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; exact h64

/-- Convert a real dyadic error bound to a nonnegative extended real. -/
theorem ofReal_one_div_two_pow (n : ℕ) :
    ENNReal.ofReal (1 / 2 ^ n) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- Separate the squared error and the squared gap. -/
theorem sq_le_of_abs_le_add {a s d : ℝ} (h : |a| ≤ s + |d|) :
    a ^ 2 ≤ 2 * s ^ 2 + 2 * d ^ 2 := by
  have ha : a ^ 2 ≤ (s + |d|) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_abs d, sq_nonneg (s - |d|)]

end SigabaNeo
