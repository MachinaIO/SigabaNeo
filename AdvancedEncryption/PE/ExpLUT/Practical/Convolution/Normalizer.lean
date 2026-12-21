import PE.ExpLUT.Practical.Convolution.Laws

/-! Finiteness and ordinary real ratios for shifted integer Gaussian sums.
Only a lower bound on the precision quadratic form is needed in addition to
the diagonal width bound. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix SigabaNeo.Lattices
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {H : Matrix ι ι ℝ}

def CoerciveAt (H : Matrix ι ι ℝ) (s : ℚ) : Prop :=
  ∀ y, y ⬝ᵥ y / variance s ≤ quad H y

theorem theta_pos (H : Matrix ι ι ℝ) (a : ι → ℝ) : 0 < theta H a :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    (le_tsum (fun x => kernel (quad H (realVec x - a))) 0)

theorem theta_zero_finite {s : ℚ} (hs : 0 < s) (hc : CoerciveAt H s) :
    theta H 0 ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum ?_)
    (lt_top_iff_ne_top.mpr (spherical_finite (ι := ι) hs)))
  intro x
  simp only [sub_zero]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (hc _)) (by norm_num)))

variable [DecidableEq ι] {s : ℚ}

theorem theta_finite (hw : Wide H) (hs : 0 < s) (hc : CoerciveAt H s) (a : ι → ℝ) :
    theta H a ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (theta_ratio hw a 0) (lt_top_iff_ne_top.mpr ?_))
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (theta_zero_finite hs hc)

def mass (H : Matrix ι ι ℝ) (a : ι → ℝ) :=
  ∑' x : ι → ℤ, Real.exp (-quad H (realVec x - a) / 2)

omit [DecidableEq ι] in
theorem mass_eq (H : Matrix ι ι ℝ) (a : ι → ℝ) :
    mass H a = (theta H a).toReal := by
  simp [mass, theta, kernel, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem mass_pos (hw : Wide H) (hs : 0 < s) (hc : CoerciveAt H s) (a : ι → ℝ) :
    0 < mass H a := by
  rw [mass_eq]
  exact ENNReal.toReal_pos (theta_pos H a).ne' (theta_finite hw hs hc a)

theorem mass_ratio (hw : Wide H) (hs : 0 < s) (hc : CoerciveAt H s)
    (hn : Fintype.card ι ≤ 2^24) (a b : ι → ℝ) : mass H a / mass H b ≤ 1+1/2^133 := by
  rw [div_le_iff₀ (mass_pos hw hs hc b), mass_eq, mass_eq]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (theta_finite hw hs hc b)) (shifted_ratio hw hn a b)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h

variable [DecidableEq κ] {A : Matrix ι κ ℝ} {b : ℝ}

theorem precZ_coercive (hQ : (cov A b (variance s)).PosDef) :
    CoerciveAt (precZ A b (variance s)) s := by
  intro y
  rw [precZ_quad]
  exact le_add_of_nonneg_right (nonneg_quad hQ.inv _)

end
end AdvancedEncryption.ExpLUT.Practical.Convolution
