import SigabaNeoStd.Lattices.Trapdoor.MP12.Perturb

/-!
# Acceptance rate of the perturbation sampler

The rejection sampler of `Perturb` proposes a spherical Gaussian and accepts
with probability `rho (correction X s g p)`. Its acceptance rate is the ratio
of the mass of the target to the mass of the proposal.

The cost is a positive definite quadratic form. Its diagonal entries are at
most `(1 + 2 dᵢ) / s²`, where `dᵢ = (g² / s²) ‖Xᵀ eᵢ‖²` measures row `i` of
the honest key. Eliminating one coordinate at a time never increases the
remaining diagonal, so the target mass is at least
`s ^ m * exp (-∑ dᵢ) * (1 - ε) ^ m`. With `∑ dᵢ ≤ 1/2` and at most `2 ^ 20`
coordinates, at least three of five attempts are accepted.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open Matrix
open scoped ENNReal Matrix
noncomputable section

variable {m k : ℕ} {X : Matrix (Fin m) (Fin k) ℝ} {s g : ℝ}

/-- The cost of a perturbation as a quadratic form. -/
def costForm (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ) : QuadraticForm ℝ (RV m) :=
  (toBilin' ((1/s^2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
    (g^2/s^4) • (X * ((complement X s g)⁻¹ * Xᵀ)))).toQuadraticMap

theorem costForm_apply (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ) (p : RV m) :
    costForm X s g p = cost X s g p := by
  have e : p ⬝ᵥ X *ᵥ ((complement X s g)⁻¹ *ᵥ (Xᵀ *ᵥ p)) =
      (Xᵀ *ᵥ p) ⬝ᵥ (complement X s g)⁻¹ *ᵥ (Xᵀ *ᵥ p) := by
    have h := adjoint_dot Xᵀ p ((complement X s g)⁻¹ *ᵥ (Xᵀ *ᵥ p))
    rwa [transpose_transpose] at h
  simp only [costForm, LinearMap.BilinMap.toQuadraticMap_apply, toBilin'_apply', add_mulVec,
    smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    cost, correction, sq_dot, e]
  ring

theorem perturbMass_eq (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ) :
    perturbMass X s g = mass (costForm X s g) 0 := by
  simp only [perturbMass, mass, sub_zero, costForm_apply]

/-- The excess of diagonal entry `i` of the cost over the spherical proposal. -/
def rowGap (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ) (i : Fin m) : ℝ :=
  g^2/s^2 * sq (Xᵀ *ᵥ Pi.single i 1)

theorem rowGap_nonneg (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ) (i : Fin m) :
    0 ≤ rowGap X s g i :=
  mul_nonneg (by positivity) (sq_nonneg' _)

namespace Gap

theorem costForm_pos (h : Gap X s g) (p : RV m) (hp : p ≠ 0) : 0 < costForm X s g p := by
  rw [costForm_apply, cost]
  exact add_pos_of_pos_of_nonneg (div_pos (sq_pos' hp) (pow_pos h.s_pos 2))
    (h.correction_nonneg p)

/-- The diagonal of the cost. -/
theorem cost_single_le (h : Gap X s g) (i : Fin m) :
    cost X s g (Pi.single i 1) ≤ (1 + 2 * rowGap X s g i) / s^2 := by
  have hs := h.s_pos
  have e : sq (Pi.single i 1 : RV m) = 1 := by
    simp [sq, Pi.single_apply]
  have hu := mul_le_mul_of_nonneg_left (h.inverse_upper (Xᵀ *ᵥ Pi.single i 1))
    (show 0 ≤ g^2/s^4 by positivity)
  rw [cost, correction, e, rowGap]
  have e' : (1 + 2 * (g^2/s^2 * sq (Xᵀ *ᵥ Pi.single i 1))) / s^2 =
      1/s^2 + g^2/s^4 * (2 * sq (Xᵀ *ᵥ Pi.single i 1)) := by
    field_simp
  rw [e']
  linarith

/-- The target mass, with one factor per coordinate. -/
theorem mass_ge (h : Gap X s g) (hd : ∑ i, rowGap X s g i ≤ 1/2) :
    ENNReal.ofReal (s^m * Real.exp (-∑ i, rowGap X s g i)) * lower 0 ^ m ≤
      perturbMass X s g := by
  have hs := h.s_pos
  have hle (i : Fin m) : rowGap X s g i ≤ 1/2 :=
    (Finset.single_le_sum (fun j _ ↦ rowGap_nonneg X s g j) (Finset.mem_univ i)).trans hd
  have hw (i : Fin m) : floorWidth 0 ≤ s * Real.exp (-rowGap X s g i) := by
    have he : 1/2 ≤ Real.exp (-rowGap X s g i) := by
      linarith [Real.add_one_le_exp (-rowGap X s g i), hle i]
    have hf : floorWidth 0 = 7 := by simp [floorWidth, amp]
    nlinarith [h.width]
  have hq (i : Fin m) :
      (s * Real.exp (-rowGap X s g i))^2 * costForm X s g (Pi.single i 1) ≤ 1 := by
    have hx := Real.add_one_le_exp (2 * rowGap X s g i)
    have hc := h.cost_single_le i
    have he : Real.exp (-rowGap X s g i)^2 * Real.exp (2 * rowGap X s g i) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    have hn : 0 ≤ (s * Real.exp (-rowGap X s g i))^2 := sq_nonneg _
    rw [costForm_apply]
    calc
      _ ≤ (s * Real.exp (-rowGap X s g i))^2 * ((1 + 2 * rowGap X s g i) / s^2) :=
        mul_le_mul_of_nonneg_left hc hn
      _ = Real.exp (-rowGap X s g i)^2 * (1 + 2 * rowGap X s g i) := by
        field_simp
      _ ≤ Real.exp (-rowGap X s g i)^2 * Real.exp (2 * rowGap X s g i) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 1 := he
  have hm := mass_lower (ℓ := 0) (costForm X s g) h.costForm_pos
    (fun i ↦ s * Real.exp (-rowGap X s g i)) hw hq 0
  rw [← perturbMass_eq] at hm
  refine le_of_eq_of_le ?_ hm
  congr 1
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (mul_pos hs (Real.exp_pos _)).le,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.sum_neg_distrib]

/-- **Acceptance rate.** A key whose rows satisfy `∑ dᵢ ≤ 1/2` is accepted in at
least three of five attempts. The dimension bound covers every CUDA profile. -/
theorem acceptProb_ge (h : Gap X s g)
    (hd : ∑ i, g^2/s^2 * sq (Xᵀ *ᵥ Pi.single i 1) ≤ 1/2) (hm : m ≤ 2^20) :
    ENNReal.ofReal (3/5) ≤ h.acceptProb := by
  have hs := h.s_pos
  have hs7 : floorWidth 0 ≤ s := by
    have hf : floorWidth 0 = 7 := by simp [floorWidth, amp]
    linarith [h.width]
  set D := ∑ i, rowGap X s g i with hD
  have hD' : D ≤ 1/2 := hd
  have hlow := h.mass_ge hd
  have hup : scalarMass s 0 ^ m ≤ (ENNReal.ofReal s * upper 0) ^ m := by
    have hb := (scalar_band hs7 0).2
    rw [pow_one] at hb
    exact pow_le_pow_left' hb m
  -- The numerical core.
  have hε : (m : ℝ) * ε 0 ≤ 1/1000 := by
    have hm' : (m : ℝ) ≤ 2^20 := by exact_mod_cast hm
    have he : ε 0 = 1/2^190 := by simp [ε]
    rw [he]
    calc (m : ℝ) * (1/2^190) ≤ 2^20 * (1/2^190) := by gcongr
      _ ≤ 1/1000 := by norm_num
  have hε0 := ε_pos 0
  have hε1 := ε_small 0
  have hb : 1 - (m:ℝ) * ε 0 ≤ (1 - ε 0)^m := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -ε 0 by linarith) m
  have hab : (1 + ε 0)^m * (1 - ε 0)^m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have ha0 : 0 ≤ (1 + ε 0)^m := by positivity
  have hb0 : 0 ≤ (1 - ε 0)^m := pow_nonneg (by linarith) _
  have hexp : 20/33 ≤ Real.exp (-D) := by
    have h1 : Real.exp (1/2) ≤ 33/20 := by
      have h2 : Real.exp (1/2)^2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h3 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1/2 : ℝ)]
    have h4 : Real.exp (-(1/2)) ≤ Real.exp (-D) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at h4
    refine le_trans ?_ h4
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have hnum : 3/5 * (1 + ε 0)^m ≤ Real.exp (-D) * (1 - ε 0)^m := by
    have ha1 : (1 + ε 0)^m * (999/1000) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) ha0).trans hab
    have hb1 : (999:ℝ)/1000 ≤ (1 - ε 0)^m := by linarith
    calc 3/5 * (1 + ε 0)^m ≤ 20/33 * (999/1000) := by linarith
      _ ≤ Real.exp (-D) * (1 - ε 0)^m := mul_le_mul hexp hb1 (by norm_num) (Real.exp_pos _).le
  have hreal : 3/5 * (s * (1 + ε 0))^m ≤ s^m * Real.exp (-D) * (1 - ε 0)^m := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hnum (pow_pos hs m).le]
  have hne : scalarMass s 0 ^ m ≠ 0 := (ENNReal.pow_pos (scalar_pos _ _) _).ne'
  have hnt : scalarMass s 0 ^ m ≠ ⊤ :=
    (ENNReal.pow_lt_top (scalar_finite (by linarith [h.width]) _)).ne
  rw [acceptProb, ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl hnt)]
  refine (mul_le_mul' le_rfl hup).trans (le_trans ?_ hlow)
  rw [lower, upper, ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The probability that a single attempt is rejected. -/
theorem rejectProb_le (h : Gap X s g)
    (hd : ∑ i, g^2/s^2 * sq (Xᵀ *ᵥ Pi.single i 1) ≤ 1/2) (hm : m ≤ 2^20) :
    1 - h.acceptProb ≤ ENNReal.ofReal (2/5) := by
  refine (tsub_le_tsub_left (h.acceptProb_ge hd hm) 1).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-- **Retry budget.** Attempts are independent, so the probability that all of
128 attempts are rejected is the 128th power of the single rejection rate. -/
theorem reject_all_le (h : Gap X s g)
    (hd : ∑ i, g^2/s^2 * sq (Xᵀ *ᵥ Pi.single i 1) ≤ 1/2) (hm : m ≤ 2^20) :
    (1 - h.acceptProb) ^ 128 ≤ ENNReal.ofReal (1/2^160) := by
  refine (pow_le_pow_left' (h.rejectProb_le hd hm) 128).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end Gap

end
end SigabaNeo.Lattices.Trapdoor.MP12
