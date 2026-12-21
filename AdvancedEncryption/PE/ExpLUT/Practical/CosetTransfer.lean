import PE.ExpLUT.Practical.CenterError
import PE.ExpLUT.Practical.Comparison

/-! Transfer exact-center gadget densities to syndrome masses, conditional
gadget TV and target-fiber mass. This separates the outstanding pointwise
Gaussian estimates from the conditioning and fixed-point error analysis. -/
namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV
open Cslib.Probability PreimageSampling SpectralSampler FinitePE CenterError BlockSampler
open scoped ENNReal
noncomputable section
variable {p : Params} [NeZero p.q] (I : Input p) (P : Profile p)

def densityLower := ENNReal.ofReal (1 - ε/4)
def densityUpper := ENNReal.ofReal (1 + ε/4)

def exactG := sampleG P.ok (exactTranscript P.gadget)

/-- Pointwise comparison on the digit space, with no normalizer or TV
estimate assumed on any fiber. -/
structure GadgetDensity (u : ℝ≥0∞) : Prop where
  lower : ∀ z, densityLower * u * exactG P (G z) z ≤ gadgetBase (scheme I P) z
  upper : ∀ z, gadgetBase (scheme I P) z ≤ densityUpper * u * exactG P (G z) z

variable {u : ℝ≥0∞}

private theorem restrict_mass {α : Type} (F : Set α) (q : PMF α) (c : ℝ≥0∞)
    (h : ∀ z ∈ q.support, z ∈ F) :
    ∑' z, F.indicator (fun t => c * q t) z = c := by
  have eq (z : α) : F.indicator (fun t => c * q t) z = c * q z := by
    by_cases hz : z ∈ F
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz, (PMF.apply_eq_zero_iff q z).mpr (mt (h z) hz), mul_zero]
  simp_rw [eq]
  rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]

theorem syndrome_mass (h : GadgetDensity I P u) (v : Compact.R p) :
    (gadgetBase (scheme I P)).toOuterMeasure (gFiber v) ∈ Set.Icc (densityLower * u) (densityUpper * u) := by
  have norm := restrict_mass (gFiber v) (exactG P v)
  have supp (z : Digits p) (hz : z ∈ (exactG P v).support) : z ∈ gFiber v :=
    sampleG_exact P.ok _ v hz
  rw [Set.mem_Icc, PMF.toOuterMeasure_apply]
  constructor
  · rw [← norm (densityLower * u) supp]
    apply tsum_le_tsum
    intro z
    by_cases hz : z ∈ gFiber v
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← (show G z = v from hz)]
      exact h.lower z
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  · rw [← norm (densityUpper * u) supp]
    apply tsum_le_tsum
    intro z
    by_cases hz : z ∈ gFiber v
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← (show G z = v from hz)]
      exact h.upper z
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

theorem exactG_tv (h : GadgetDensity I P u) (v : Compact.R p) :
    CloseTo (exactG P v) (idealG (gadgetBase (scheme I P)) (gadget_nonempty (scheme I P)) v)
      (ENNReal.ofReal (3*ε/4)) := by
  let B := gadgetBase (scheme I P)
  let m := B.toOuterMeasure (gFiber v)
  have hm : m ≠ 0 := by
    obtain ⟨z,hz,hs⟩ := gadget_nonempty (scheme I P) v
    have hp : 0 < B z := pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hs)
    unfold m
    rw [PMF.toOuterMeasure_apply]
    have hb := le_tsum ((gFiber v).indicator (fun t => B t)) z
    rw [Set.indicator_of_mem hz] at hb
    exact (hp.trans_le hb).ne'
  have hf : m ≠ ⊤ := PMF.toOuterMeasure_ne_top _ _
  have ratio : ENNReal.ofReal (1-3*ε/4) * densityUpper ≤ densityLower := by
    rw [densityUpper, densityLower, ← ENNReal.ofReal_mul (by norm_num [ε])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [ε])
  apply CloseTo.of_le_apply (by norm_num [ε])
  intro z
  by_cases hz : z ∈ gFiber v
  · rw [idealG, PMF.filter_apply, Set.indicator_of_mem hz, ← PMF.toOuterMeasure_apply]
    change ENNReal.ofReal (1-3*ε/4) * (B z * m⁻¹) ≤ _
    apply (ENNReal.mul_le_mul_iff_left hm hf).mp
    rw [mul_assoc, mul_assoc, ENNReal.inv_mul_cancel hm hf, mul_one]
    calc
      _ ≤ ENNReal.ofReal (1-3*ε/4) * (densityUpper * u * exactG P v z) := by
        rw [← (show G z = v from hz)]
        exact mul_le_mul_right (h.upper z) _
      _ = (ENNReal.ofReal (1-3*ε/4) * densityUpper) * u * exactG P v z := by ring
      _ ≤ _ := by
        rw [mul_comm (exactG P v z)]
        exact mul_le_mul_left ((mul_le_mul_left ratio u).trans (syndrome_mass I P h v).1) _
  · rw [idealG, PMF.filter_apply_eq_zero_of_notMem _ hz, mul_zero]
    exact zero_le

/-- Every translate sees some syndrome. A lower bound for all the syndromes
therefore survives an arbitrary independent perturbation. -/
theorem convolution_mass (h : GadgetDensity I P u) (A : PMF (Column p)) :
    densityLower * u ≤ (convolution I.T A (gadgetBase (scheme I P))).toOuterMeasure (fiber I) := by
  rw [convolution, PMF.toOuterMeasure_bind_apply]
  calc
    _ = ∑' y, A y * (densityLower * u) := by rw [ENNReal.tsum_mul_right, A.tsum_coe, one_mul]
    _ ≤ _ := by
      refine tsum_le_tsum fun y => mul_le_mul_right ?_ _
      rw [PMF.toOuterMeasure_map_apply]
      exact (syndrome_mass I P h (syndrome I y)).1.trans
        (MeasureTheory.measure_mono fun _ hz => preimage_eq I hz)

theorem target_mass (h : GadgetDensity I P u)
    (hc : ∀ x ∈ fiber I, convolution I.T (P.reference I.T) (gadgetBase (scheme I P)) x ≤
      densityUpper * targetBase p x) :
    ENNReal.ofReal (1-ε) * u ≤ (targetBase p).toOuterMeasure (fiber I) := by
  have ratio : densityUpper * ENNReal.ofReal (1-ε) ≤ densityLower := by
    rw [densityUpper, densityLower, ← ENNReal.ofReal_mul (by norm_num [ε])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [ε])
  apply (ENNReal.mul_le_mul_iff_right
    (show densityUpper ≠ 0 from (ENNReal.ofReal_pos.mpr (by norm_num [ε])).ne')
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc]
  refine ((mul_le_mul_left ratio u).trans (convolution_mass I P h (P.reference I.T))).trans ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ fiber I
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact hc x hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

theorem analytic_of_density (h : GadgetDensity I P u)
    (hc : ∀ x ∈ fiber I, convolution I.T (P.reference I.T) (gadgetBase (scheme I P)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase p x) (densityUpper * targetBase p x))
    (hs : CloseTo (untruncated (scheme I P)) (P.reference I.T) (ENNReal.ofReal ε))
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) : Analytic I P := by
  refine ⟨hs, fun v => ?_, u, fun v => ?_, target_mass I P h (fun x hx => (hc x hx).2),
    fun x hx => (hc x hx).1⟩
  · apply ((sampleG_center P hf hw hn v).trans (exactG_tv I P h v)).mono
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [ε])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [ε])
  · exact (syndrome_mass I P h v).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num [ε])) _)

omit [NeZero p.q] in
/-- Center truncation plus canonical CDT error on the whole GPV schedule. -/
theorem canonical_exact (sur : Surrogate P) (hf : P.gadget.f = 64)
    (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (v : Compact.R p) :
    CloseTo (sampleG P.ok (GPV.transcript P.gadget) v)
      (exactG P v) (ENNReal.ofReal (1/2^50)) := by
  apply ((gpv_cdt_tv P sur v).trans (sampleG_center P hf hw hn v)).mono
  rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h : ((p.n*p.tau : ℕ) : ℝ) ≤ 2^20 := by exact_mod_cast hn
  linarith

theorem small_canonical (v : Compact.R small) :
    CloseTo (sampleG smallProfile.ok (GPV.transcript smallProfile.gadget) v)
      (exactG smallProfile v) (ENNReal.ofReal (1/2^50)) :=
  canonical_exact _ small_surrogate rfl small_gpv_width (by decide +kernel) v

theorem noisy_canonical (v : Compact.R smallNoisy) :
    CloseTo (sampleG noisyProfile.ok (GPV.transcript noisyProfile.gadget) v)
      (exactG noisyProfile v) (ENNReal.ofReal (1/2^50)) :=
  canonical_exact _ noisy_surrogate rfl noisy_gpv_width (by decide +kernel) v

theorem calendar_canonical (v : Compact.R calendar) :
    CloseTo (sampleG calendarProfile.ok (GPV.transcript calendarProfile.gadget) v)
      (exactG calendarProfile v) (ENNReal.ofReal (1/2^50)) :=
  canonical_exact _ calendar_surrogate rfl calendar_gpv_width (by decide +kernel) v

/-- This comparison keeps the finite spectral transform and changes only
the sampling of white inputs, independent rounding and GPV digits. -/
def exactStages := run I (untruncated (scheme I P)) (exactG P)

theorem canonical_stages (sur : Surrogate P) (hf : P.gadget.f = 64)
    (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (hc : p.mB*p.n ≤ 2^24) :
    CloseTo (impl I (scheme I P)) (exactStages I P) (ENNReal.ofReal (1/2^47)) := by
  have h₁ : 1 ≤ (scheme I P).width := by
    simp only [scheme, sur.rounding]
    linarith [Smoothing.rounding_width]
  have h₂ : (scheme I P).width * Real.sqrt (scheme I P).M ≤ (scheme I P).roundCut := by
    have hh : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    simp only [scheme, sur.rounding, sur.roundPower, sur.roundRadius]
    norm_num at hh
    norm_num [trapdoorStdDev, show Real.sqrt 64 = 8 by norm_num [Real.sqrt_eq_iff_mul_self_eq]]
    linarith
  unfold impl samplePre run exactStages
  apply CloseTo.mono ((perturb_tv (scheme I P) h₁ h₂).bind fun y _ =>
    (canonical_exact P sur hf hw hn (syndrome I y)).map (fun z => y + stack I.T z))
  rw [← ENNReal.ofReal_add (add_nonneg (seedError_nonneg _) (roundingError_nonneg _))
    (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he : ((p.mB*p.n : ℕ) : ℝ) ≤ 2^24 := by exact_mod_cast hc
  linarith [seed_bound I P sur, round_bound I P sur]

local instance : NeZero small.q := ⟨by decide +kernel⟩
local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩
local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem small_stages (I : Input small) :
    CloseTo (impl I (scheme I smallProfile)) (exactStages I smallProfile)
      (ENNReal.ofReal (1/2^47)) :=
  canonical_stages I _ small_surrogate rfl small_gpv_width (by decide +kernel) (by decide +kernel)

theorem noisy_stages (I : Input smallNoisy) :
    CloseTo (impl I (scheme I noisyProfile)) (exactStages I noisyProfile)
      (ENNReal.ofReal (1/2^47)) :=
  canonical_stages I _ noisy_surrogate rfl noisy_gpv_width (by decide +kernel) (by decide +kernel)

theorem calendar_stages (I : Input calendar) :
    CloseTo (impl I (scheme I calendarProfile)) (exactStages I calendarProfile)
      (ENNReal.ofReal (1/2^47)) :=
  canonical_stages I _ calendar_surrogate rfl calendar_gpv_width (by decide +kernel) (by decide +kernel)

/-- Remaining estimates for the generated 64-bit tables and perturbation.
The integer coset masses still require identification with the projected
gadget law and the exact transcript. -/
structure Estimates (D : Tables p) : Prop where
  scalar : GaussianChecks P D
  digit : ∃ u, GadgetDensity I P u
  convolution_bound : ∀ x ∈ fiber I,
    convolution I.T (P.reference I.T) (gadgetBase (scheme I P)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase p x) (densityUpper * targetBase p x)
  perturbation : CloseTo (untruncated (scheme I P)) (P.reference I.T) (ENNReal.ofReal ε)

theorem generated_comparison (h : Initialized P factors) (w : ScalarWidths P)
    (s : Surrogate P) (t : GaussianTables P (generated P factors h))
    (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e) (hn : p.n*p.tau ≤ 2^20)
    (e : Estimates I P (generated P factors h)) :
    CloseTo (FiniteSampler.column I P (generated P factors h)).law
      ((ideal I P.ok).map some) (ENNReal.ofReal (bound p)) := by
  obtain ⟨u, hu⟩ := e.digit
  exact FiniteSampler.column_tv I P _ s (gaussian_trials I P h w s t e.scalar)
    (analytic_of_density I P hu e.convolution_bound e.perturbation h.precision hw hn)

theorem small_generated_comparison (I : Input small)
    (e : Estimates I smallProfile (generated smallProfile factors smallInitialized)) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (1/2^35)) := by
  apply (generated_comparison I _ _ small_widths small_surrogate small_gaussians
    small_gpv_width (by decide +kernel) e).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [bound, calls, ε, Params.mB, small])

theorem noisy_generated_comparison (I : Input smallNoisy)
    (e : Estimates I noisyProfile (generated noisyProfile factors noisyInitialized)) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (1/2^35)) := by
  apply (generated_comparison I _ _ noisy_widths noisy_surrogate noisy_gaussians
    noisy_gpv_width (by decide +kernel) e).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [bound, calls, ε, Params.mB, smallNoisy, small])

theorem calendar_generated_comparison (I : Input calendar)
    (e : Estimates I calendarProfile (generated calendarProfile factors calendarInitialized)) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (1/2^23)) := by
  apply (generated_comparison I _ _ calendar_widths calendar_surrogate calendar_gaussians
    calendar_gpv_width (by decide +kernel) e).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [bound, calls, ε, Params.mB, calendar])

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV
