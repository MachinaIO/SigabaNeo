import PE.ExpLUT.Practical.PracticalProfiles
import SigabaNeoStd.Lattices.Gaussian.Z

/-! Nonzero dual Gaussian mass for the integer lattice. Widths here are
in lattice units (standard deviation multiplied by √(2π)). -/
namespace AdvancedEncryption.ExpLUT.Practical.Smoothing
open SigabaNeo.Lattices PreimageSampling FinitePE
open ProbabilityTheory ZLattice MeasureTheory
open scoped ENNReal
noncomputable section

private theorem decay {s : ℝ} (hs : 8 ≤ s) :
    Real.exp (-(Real.pi * s^2)) ≤ (1/6)^64 := by
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le 64)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h := mul_le_mul (le_of_lt Real.pi_gt_three)
    (pow_le_pow_left₀ (by norm_num) hs 2) (by norm_num) Real.pi_pos.le
  norm_num at h ⊢
  linarith

/-- Covers all scalar widths used in GPV and the independent rounding step. -/
theorem integer {s : ℝ} (hs : 8 ≤ s) :
    dualMassE B0 s ≤ ENNReal.ofReal (1/2^160) := by
  classical
  refine (dualMassE_le B0 s).trans ?_
  have h : ∑' v : Fin 1 → ℤ, (if v ≠ 0 ∧ Orth B0 v then wt s 1 v else 0) ≤
      ∑' v : Fin 1 → ℤ, wt1 s v := by
    refine tsum_le_tsum fun v => ?_
    split_ifs with hv
    · unfold wt wt1
      rw [ite_eq_right hv.1]
      simp
    · exact zero_le
  refine h.trans (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top ?_)
  rw [tsum_wt1_add_one, pow_one]
  refine (tsum_g1_le_large (by positivity)).trans ?_
  have he : Real.exp (-(Real.pi * s^2)) ≤ 1/4 :=
    (decay hs).trans (by norm_num)
  rw [geom_eq (Real.exp_pos _).le (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  refine (ratio_le (Real.exp_pos _).le he).trans ?_
  linarith [decay hs]

theorem unit_covolume : covolume (perp B0) = 1 := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have h : perp B0 = Submodule.span ℤ (Set.range b.toBasis) := by
    refine le_antisymm (perp_le _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have hi := mem_perp_B0 (((1 : ℕ) : ℤ) • Pi.single i (1 : ℤ))
    rw [embed_q_single (q := 1)] at hi
    simpa [b] using hi
  rw [h, covolume_eq_det_mul_measureReal _ volume (b.toBasis.restrictScalars ℤ) b.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis volume)]
  have he : ((↑) ∘ (b.toBasis.restrictScalars ℤ)) = ⇑b.toBasis :=
    funext fun i => b.toBasis.restrictScalars_apply ℤ i
  rw [he, Module.Basis.det_self, abs_one, one_mul, measureReal_def]
  change (volume (parallelepiped b)).toReal = 1
  rw [b.volume_parallelepiped, ENNReal.toReal_one]

/-- Poisson summation transfers the dual estimate to every shifted coset. -/
theorem shifted {s : ℝ} (hs : 8 ≤ s) (c : EuclideanSpace ℝ (Fin 1)) :
    gaussianMass (perp B0) s c ∈ Set.Icc
      (s / covolume (perp B0) * (1 - 1/2^160))
      (s / covolume (perp B0) * (1 + 1/2^160)) := by
  have hp : 0 < s := by linarith
  have h : gaussianMass (dualPerp B0) (1 / s) 0 - 1 ≤ 1/2^160 := by
    rw [gaussianMass_zero_sub_one_eq_tsum (dualPerp B0) (1 / s) (by positivity)]
    by_cases hsum : Summable (fun z : ↥{z : dualPerp B0 | z ≠ 0} =>
      gaussianWeight (1 / s) ((z : dualPerp B0) : EuclideanSpace ℝ (Fin 1)))
    · apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2^160)).mp
      rw [ENNReal.ofReal_tsum_of_nonneg (fun z => (gaussianWeight_pos _ _).le) hsum]
      exact integer hs
    · rw [tsum_eq_zero_of_not_summable hsum]
      norm_num
  simpa only [finrank_euclideanSpace_fin, pow_one] using
    gaussianMass_mem_Icc_of_dual_mass_le (perp B0) s hp (1 / 2^160) h c

/-- Uniform comparison of the normalizers at two arbitrary centers. -/
theorem center_ratio {s : ℝ} (hs : 8 ≤ s) (c d : EuclideanSpace ℝ (Fin 1)) :
    gaussianMass (perp B0) s c / gaussianMass (perp B0) s d ≤ 1 + 1/2^158 := by
  have hp : 0 < s := by linarith
  rw [div_le_iff₀ (gaussianMass_pos _ _ hp d)]
  refine (shifted hs c).2.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (shifted hs d).1 (by positivity : (0:ℝ) ≤ 1 + 1/2^158)))
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left (by norm_num)
  exact div_nonneg hp.le (covolume_pos (perp B0)).le

variable {p : Params}

/-- Compare the product of the scalar normalizers along two arbitrary
center paths. This accounts for the normalization factors only. -/
def normalizers (P : SpectralSampler.Profile p) (c : GPV.Event p → EuclideanSpace ℝ (Fin 1)) :=
  ((GPV.schedule p).map fun e => gaussianMass (perp B0) (GPV.width P.gadget.s e) (c e)).prod

theorem normalizers_le (P : SpectralSampler.Profile p)
    (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e) (hn : p.n * p.tau ≤ 2^20)
    (c d : GPV.Event p → EuclideanSpace ℝ (Fin 1)) :
    normalizers P c ≤ (1 + 1/2^137) * normalizers P d := by
  let prod (f : GPV.Event p → EuclideanSpace ℝ (Fin 1)) (l : List (GPV.Event p)) :=
    (l.map fun e => gaussianMass (perp B0) (GPV.width P.gadget.s e) (f e)).prod
  have pos (f : GPV.Event p → EuclideanSpace ℝ (Fin 1)) (l : List (GPV.Event p)) : 0 < prod f l := by
    induction l with
    | nil => exact zero_lt_one
    | cons e l ih =>
      have hs : 0 < GPV.width P.gadget.s e := by linarith [hw e]
      exact mul_pos (gaussianMass_pos _ _ hs _) ih
  have aux (l : List (GPV.Event p)) (hl : l.length ≤ 2^20) :
      prod c l ≤ (1 + l.length * (1/2^157)) * prod d l := by
    induction l with
    | nil => simp [prod]
    | cons e l ih =>
      have hs : 0 < GPV.width P.gadget.s e := by linarith [hw e]
      have hu := (div_le_iff₀ (gaussianMass_pos (perp B0) _ hs (d e))).mp
        (center_ratio (hw e) (c e) (d e))
      have ht : l.length ≤ 2^20 := by simp only [List.length_cons] at hl; omega
      have he : (l.length : ℝ) ≤ 2^20 := by exact_mod_cast ht
      refine (mul_le_mul hu (ih ht) (pos c l).le
        ((gaussianMass_pos _ _ hs (c e)).le.trans hu)).trans ?_
      rw [mul_mul_mul_comm]
      unfold prod
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
      apply mul_le_mul_of_nonneg_right _ (pos d (e :: l)).le
      linarith
  refine (aux (GPV.schedule p) (by rwa [GPV.schedule_length P.ok])).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pos d _).le
  rw [GPV.schedule_length P.ok]
  have he : ((p.n * p.tau : ℕ) : ℝ) ≤ 2^20 := by exact_mod_cast hn
  linarith

theorem small_normalizers (c d : GPV.Event small → EuclideanSpace ℝ (Fin 1)) :
    normalizers smallProfile c ≤ (1 + 1/2^137) * normalizers smallProfile d :=
  normalizers_le _ small_gpv_width (by decide +kernel) c d

theorem noisy_normalizers (c d : GPV.Event smallNoisy → EuclideanSpace ℝ (Fin 1)) :
    normalizers noisyProfile c ≤ (1 + 1/2^137) * normalizers noisyProfile d :=
  normalizers_le _ noisy_gpv_width (by decide +kernel) c d

theorem calendar_normalizers (c d : GPV.Event calendar → EuclideanSpace ℝ (Fin 1)) :
    normalizers calendarProfile c ≤ (1 + 1/2^137) * normalizers calendarProfile d :=
  normalizers_le _ calendar_gpv_width (by decide +kernel) c d

theorem rounding_width : 8 ≤ Real.sqrt (2 * Real.pi) * (trapdoorStdDev : ℝ) := by
  have h : 2 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  exact (show (8:ℝ) = 2*4 by norm_num).le.trans
    (mul_le_mul h (by norm_num [trapdoorStdDev]) (by norm_num) (by positivity))

theorem rounding : dualMassE B0 (Real.sqrt (2 * Real.pi) * (trapdoorStdDev : ℝ)) ≤
    ENNReal.ofReal (1/2^160) :=
  integer rounding_width

theorem small_digit (e : GPV.Event small) :
    dualMassE B0 (GPV.width smallProfile.gadget.s e) ≤ ENNReal.ofReal (1/2^160) :=
  integer (small_gpv_width e)

theorem noisy_digit (e : GPV.Event smallNoisy) :
    dualMassE B0 (GPV.width noisyProfile.gadget.s e) ≤ ENNReal.ofReal (1/2^160) :=
  integer (noisy_gpv_width e)

theorem calendar_digit (e : GPV.Event calendar) :
    dualMassE B0 (GPV.width calendarProfile.gadget.s e) ≤ ENNReal.ofReal (1/2^160) :=
  integer (calendar_gpv_width e)

end
end AdvancedEncryption.ExpLUT.Practical.Smoothing
