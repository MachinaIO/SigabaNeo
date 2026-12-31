import SigabaNeoStd.Lattices.Gaussian.Facts

/-!
# Gaussian mass at arbitrary real centers

The one-dimensional estimate below is used for both the radix sampler and
the conditional Gaussian in the MP12 convolution. The exponent argument to
`rho` includes division by the squared width, and does not include pi.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open ZLattice ProbabilityTheory MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

def rho (a : ℝ) := ENNReal.ofReal (Real.exp (-Real.pi * a))

theorem rho_pos (a : ℝ) : 0 < rho a := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
theorem rho_lt_top (a : ℝ) : rho a < ⊤ := ENNReal.ofReal_lt_top

@[simp] theorem rho_zero : rho 0 = 1 := by simp [rho]

theorem rho_add (a b : ℝ) : rho (a+b) = rho a * rho b := by
  rw [rho, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

theorem rho_anti : Antitone rho := fun a b h ↦ by
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr Real.pi_pos.le))

theorem rho_le_one {a : ℝ} (ha : 0 ≤ a) : rho a ≤ 1 := by
  simpa only [rho_zero] using rho_anti ha

variable {ℓ : ℕ}

/-- Increasing the level scales the minimum width and the number of bits
of statistical precision together. Level zero suffices for the CUDA profile. -/
def amp (ℓ : ℕ) : ℝ := ℓ + 1
def floorWidth (ℓ : ℕ) := 7 * amp ℓ
def ε (ℓ : ℕ) : ℝ := 1 / 2^(190*(ℓ+1))
def lower (ℓ : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1-ε ℓ)
def upper (ℓ : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1+ε ℓ)

theorem one_le_amp (ℓ : ℕ) : 1 ≤ amp ℓ := by unfold amp; simp
theorem amp_pos (ℓ : ℕ) : 0 < amp ℓ := zero_lt_one.trans_le (one_le_amp _)
theorem floorWidth_ge (ℓ : ℕ) : 7 ≤ floorWidth ℓ := by
  unfold floorWidth
  linarith [one_le_amp ℓ]

theorem ε_pos (ℓ : ℕ) : 0 < ε ℓ := by unfold ε; positivity
theorem ε_small (ℓ : ℕ) : ε ℓ ≤ 1/4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))
theorem lower_pos (ℓ : ℕ) : 0 < lower ℓ := ENNReal.ofReal_pos.mpr (by linarith [ε_small ℓ])
theorem upper_pos (ℓ : ℕ) : 0 < upper ℓ := ENNReal.ofReal_pos.mpr (by linarith [ε_pos ℓ])
theorem lower_lt_top (ℓ : ℕ) : lower ℓ < ⊤ := ENNReal.ofReal_lt_top
theorem upper_lt_top (ℓ : ℕ) : upper ℓ < ⊤ := ENNReal.ofReal_lt_top

/-- A mass in an interval with one factor per scalar draw. -/
def Band (ℓ k : ℕ) (c a : ℝ≥0∞) : Prop :=
  c * lower ℓ ^ k ≤ a ∧ a ≤ c * upper ℓ ^ k

theorem Band.mul {k l : ℕ} {c d a b : ℝ≥0∞} (h : Band ℓ k c a) (g : Band ℓ l d b) :
    Band ℓ (k+l) (c*d) (a*b) := by
  unfold Band
  rw [pow_add, pow_add, mul_mul_mul_comm c d, mul_mul_mul_comm c d]
  exact ⟨mul_le_mul' h.1 g.1, mul_le_mul' h.2 g.2⟩

private theorem dual_int : dualPerp B0 = perp B0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, _⟩ := dual_scaled_int B0 x hx
    have e : x = embed 1 y := by ext i; simpa [embed] using hy i
    exact e.symm ▸ mem_perp_B0 y
  · intro hx
    obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hx
    apply (LinearMap.BilinForm.mem_dualSubmodule _).mpr
    intro y hy
    obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hy
    apply Submodule.mem_one.mpr
    refine ⟨v 0 * u 0, ?_⟩
    change ((v 0 * u 0 : ℤ) : ℝ) = ⟪embed 1 u, embed 1 v⟫
    simp [PiLp.inner_apply, embed, mul_comm]

/-- Poisson summation at width one fixes the normalization. -/
private theorem covolume_int : covolume (perp B0) volume = 1 := by
  have h := gaussianMass_eq_tsum_dual (perp B0) 1 (by norm_num) 0
  have hdual : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (perp B0) = perp B0 := dual_int
  rw [hdual] at h
  have z : gaussianMass (perp B0) 1 0 =
      (covolume (perp B0) volume)⁻¹ * gaussianMass (perp B0) 1 0 := by
    apply Complex.ofReal_inj.mp
    simpa [gaussianMass, Complex.ofReal_tsum] using h
  have hpos := gaussianMass_pos (perp B0) 1 (by norm_num) 0
  have he := mul_right_cancel₀ hpos.ne' (z.symm.trans (one_mul _).symm)
  exact inv_eq_one.mp he

private theorem exp_small {s : ℝ} (hs : floorWidth ℓ ≤ s) :
    Real.exp (-(Real.pi * s^2)) ≤ ε ℓ / 3 := by
  have hx : ((49*(ℓ+1) : ℕ) : ℝ) * 3 ≤ Real.pi * s^2 := by
    rw [mul_comm]
    apply mul_le_mul Real.pi_gt_three.le _ (by positivity) Real.pi_pos.le
    push_cast
    unfold floorWidth amp at hs
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hb : 16 ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    rw [show (3 : ℝ) = ↑(3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) h
  have h1 := pow_le_pow_left₀ (by norm_num) hb (49*(ℓ+1))
  rw [← Real.exp_nat_mul] at h1
  have h2 : (2:ℝ)^(190*(ℓ+1)) * 3 ≤ 16^(49*(ℓ+1)) := by
    calc
      _ ≤ (2:ℝ)^(190*(ℓ+1)) * 2^2 := by gcongr; norm_num
      _ ≤ (16:ℝ)^(49*(ℓ+1)) := by
        rw [← pow_add, show (16:ℝ) = 2^4 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Real.exp_neg, ← one_div, ε, show (1:ℝ) / 2^(190*(ℓ+1)) / 3 =
    1 / (2^(190*(ℓ+1)) * 3) by ring]
  exact one_div_le_one_div_of_le (by positivity) (h2.trans (h1.trans (Real.exp_le_exp.mpr hx)))

open Classical in
theorem dual_small {s : ℝ} (hs : floorWidth ℓ ≤ s) :
    gaussianMass (dualPerp B0) (1/s) 0 - 1 ≤ ε ℓ := by
  have hs' : 0 < s := by linarith [floorWidth_ge ℓ]
  rw [gaussianMass_zero_sub_one_eq_tsum _ _ (by positivity)]
  have ht : Summable (fun z : ↥{z : dualPerp B0 | z ≠ 0} ↦
      gaussianWeight (1/s) ((z.1 : dualPerp B0) : EuclideanSpace ℝ (Fin 1))) := by
    have h := (summable_gaussianWeight (dualPerp B0) (1/s) (by positivity) 0).subtype
      (fun z ↦ z ≠ 0)
    simp only [Function.comp_def, sub_zero] at h
    exact h
  apply (ENNReal.ofReal_le_ofReal_iff (ε_pos ℓ).le).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (gaussianWeight_pos _ _).le) ht]
  refine (dualMassE_le B0 s).trans ?_
  refine le_trans (b := ∑' u : Fin 1 → ℤ, wt1 s u) (tsum_le_tsum fun v ↦ ?_) ?_
  · split_ifs with h
    · unfold wt wt1
      rw [ite_eq_right h.1]
      simp
    · exact zero_le
  apply ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
  rw [tsum_wt1_add_one, pow_one]
  refine (tsum_g1_le_large (by positivity)).trans ?_
  have hp := (Real.exp_pos (-(Real.pi * s^2))).le
  have he := exp_small hs
  rw [geom_eq hp (by linarith [ε_small ℓ]), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (ε_pos ℓ).le (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((ratio_le hp (by linarith [ε_small ℓ])).trans (by linarith))

def scalarMass (s c : ℝ) := ∑' k : ℤ, rho (((k : ℝ)-c)^2 / s^2)

private def point : ℤ ≃ perp B0 where
  toFun := ptZ
  invFun z := toInt (z : EuclideanSpace ℝ (Fin 1)) 0
  left_inv := toInt_ptZ
  right_inv z := (eq_ptZ z).symm

theorem scalar_band {s : ℝ} (hs : floorWidth ℓ ≤ s) (c : ℝ) :
    Band ℓ 1 (ENNReal.ofReal s) (scalarMass s c) := by
  let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ c)
  have hs' : 0 < s := by linarith [floorWidth_ge ℓ]
  have h := gaussianMass_mem_Icc_of_dual_mass_le (perp B0) s hs' (ε ℓ) (dual_small hs) a
  rw [covolume_int] at h
  simp only [finrank_euclideanSpace, Fintype.card_fin, pow_one, div_one, Set.mem_Icc] at h
  have e : scalarMass s c = ENNReal.ofReal (gaussianMass (perp B0) s a) := by
    rw [gaussianMass, ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ (gaussianWeight_pos _ _).le) (summable_gaussianWeight _ _ hs' _),
      ← point.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [point, a, ptZ, rho, gaussianWeight, EuclideanSpace.real_norm_sq_eq, embed, div_eq_mul_inv,
      mul_assoc]
  rw [Band, pow_one, pow_one, lower, upper, e, ← ENNReal.ofReal_mul hs'.le,
    ← ENNReal.ofReal_mul hs'.le]
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

end
end SigabaNeo.Lattices.Trapdoor.MP12
