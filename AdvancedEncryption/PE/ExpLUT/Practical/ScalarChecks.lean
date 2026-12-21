import PE.ExpLUT.Practical.Scalar.Correspondence

/-! Scalar table checks for all three concrete profiles, every rounding center and
every GPV event and transcript. The finite comparison is uniform in the input. -/
namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV
open BlockSampler BlockSampler.IntegerTable PreimageSampling SpectralSampler FinitePE
open ScalarCertificate
noncomputable section

variable {p : Params} (P : Profile p)

private theorem narrow (A : Parameters) (h : A.sigma < 8 * unit) : shift A ≤ 64 := by
  have hl := (Nat.div_lt_iff_lt_mul (show 0 < unit by decide)).mpr h
  simp [shift, hl]

/-- The project square root uses the greedy integer search. The row certificate
uses Nat.sqrt with the same scaling and the same two truncations. -/
private theorem raw_sigma (hs : P.gadgetStd = DyadicProfiles.std p.betaG) (e : GPV.Event p) :
    gadgetSigma P e = DyadicProfiles.gadgetSigma p.betaG p.digitsPerLimb
      (p.qPrimes.get e.1) e.2.2.val := by
  simp only [gadgetSigma, hs, FixedPoint.sqrtRaw, FixedPoint.isqrt_eq]
  rfl

private theorem profile_checks (h : Initialized P factors) (w : ScalarWidths P)
    (hs : P.gadgetStd = DyadicProfiles.std p.betaG)
    (hc : DyadicProfiles.covered p) :
    GaussianChecks P (generated P factors h) := by
  constructor
  · refine (Scalar.gaussianUpper_eq (seedParams factors) rfl h.seed (by decide +kernel) _).le.trans ?_
    exact hc.grid
  · intro a
    have hr : shift (roundParams P factors a) ≤ 64 := by
      apply narrow
      simp only [roundParams, w.rounding]
      norm_num [trapdoorStdDev, unit]
    refine (Scalar.gaussianUpper_eq _ rfl (h.rounding a) hr _).le.trans ?_
    simp only [roundParams, w.rounding]
    exact hc.rounding a
  · intro v e d
    have hd := narrow (digitParams P factors v e d) (w.digit e)
    refine (Scalar.gaussianUpper_eq _ rfl (h.gadget v e d) hd _).le.trans ?_
    simp only [digitParams, raw_sigma P hs, P.widthEq, hs]
    exact hc.digit _ (List.get_mem _ e.1) _ e.2.2.isLt (GPV.center v 64 e d)

theorem small_checks : GaussianChecks smallProfile (generated smallProfile factors smallInitialized) :=
  profile_checks _ smallInitialized small_widths rfl DyadicProfiles.three.1

theorem noisy_checks : GaussianChecks noisyProfile (generated noisyProfile factors noisyInitialized) :=
  profile_checks _ noisyInitialized noisy_widths rfl DyadicProfiles.three.2.1

theorem calendar_checks :
    GaussianChecks calendarProfile (generated calendarProfile factors calendarInitialized) :=
  profile_checks _ calendarInitialized calendar_widths rfl DyadicProfiles.three.2.2

theorem small_trials (I : Input small) :
    Trials I smallProfile (generated smallProfile factors smallInitialized) :=
  gaussian_trials I _ smallInitialized small_widths small_surrogate small_gaussians small_checks

theorem noisy_trials (I : Input smallNoisy) :
    Trials I noisyProfile (generated noisyProfile factors noisyInitialized) :=
  gaussian_trials I _ noisyInitialized noisy_widths noisy_surrogate noisy_gaussians noisy_checks

theorem calendar_trials (I : Input calendar) :
    Trials I calendarProfile (generated calendarProfile factors calendarInitialized) :=
  gaussian_trials I _ calendarInitialized calendar_widths calendar_surrogate calendar_gaussians
    calendar_checks

theorem small_finiteChecks (I : Input small) :
    FiniteChecks I smallProfile (generated smallProfile factors smallInitialized) :=
  (trials_iff I _ smallInitialized small_widths).mp (small_trials I)

theorem noisy_finiteChecks (I : Input smallNoisy) :
    FiniteChecks I noisyProfile (generated noisyProfile factors noisyInitialized) :=
  (trials_iff I _ noisyInitialized noisy_widths).mp (noisy_trials I)

theorem calendar_finiteChecks (I : Input calendar) :
    FiniteChecks I calendarProfile (generated calendarProfile factors calendarInitialized) :=
  (trials_iff I _ calendarInitialized calendar_widths).mp (calendar_trials I)

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV
