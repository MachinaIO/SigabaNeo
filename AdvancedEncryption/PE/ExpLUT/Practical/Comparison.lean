import PE.ExpLUT.Practical.BlockMass
import PE.ExpLUT.Practical.Smoothing
import PE.ExpLUT.Practical.WhiteGrid
import PE.ExpLUT.Practical.FiniteSampler

/-! The implemented law does not read the reference perturbation. Instantiate
the comparison separately for each input, and expose the remaining finite
table inequalities without any rate assumptions. -/
namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV
open BlockSampler BlockSampler.IntegerTable PreimageSampling SpectralSampler
open SigabaNeo Cslib Cslib.Probability FinitePE CDT.Block
open scoped ENNReal
noncomputable section

variable {p : Params} (I : Input p) (P : Profile p) (D : Tables p)

structure FiniteChecks : Prop where
  grid : finiteExcess D.seed.bins 64 (seedSpec (scheme I P)) ≤ ENNReal.ofReal (1/2^50)
  rounding : ∀ a, finiteExcess (D.rounding a).bins 64
    (CDT.roundDraw (scheme I P).pos a P.gadget.f P.roundCut P.gadget.k) ≤ ENNReal.ofReal (1/2^50)
  digit : ∀ v e d, finiteExcess (D.gadget v e d).bins 64
    (finiteDigit P v e d) ≤ ENNReal.ofReal (1/2^50)

structure ScalarWidths : Prop where
  rounding : P.roundingStd = trapdoorStdDev
  digit : ∀ e, gadgetSigma P e < 8 * unit

theorem small_widths : ScalarWidths smallProfile := ⟨rfl, fun e => (smallSigma e).2⟩
theorem noisy_widths : ScalarWidths noisyProfile := ⟨rfl, fun e => (noisySigma e).2⟩
theorem calendar_widths : ScalarWidths calendarProfile := ⟨rfl, fun e => (calendarSigma e).2⟩

private theorem narrow_shift {A : Parameters} (h : Valid A) (hs : A.sigma < 8 * unit) :
    (table A h).bins.shift = 0 := by
  have hl : A.sigma / unit < 8 := (Nat.div_lt_iff_lt_mul (by unfold unit; positivity)).mpr hs
  simp [table, shift, hl]

/-- Point masses on the literal 192 × 128 bit tape, including the abort
mass, and the least TV budget relative to any scalar law. -/
structure TapeFormula (t : Table) : Prop where
  pointwise : ∀ z, (FiniteSampler.retries t 128).law z = capped t.bins 64 128 z
  distance : ∀ (μ : PMF ℤ) δ,
    CloseTo ((BitString.uniformList FiniteSampler.width).map (FiniteSampler.sample t))
      (μ.map some) δ ↔ finiteTV t.bins 64 128 μ ≤ δ

private theorem tape_formula (t : Table) (h : t.bins.shift ≤ 64) : TapeFormula t := by
  constructor
  · intro z
    rw [FiniteSampler.retries_law, retry_eq _ _ h]
  · intro μ δ
    rw [FiniteSampler.sample_law]
    exact finiteTV_iff _ _ h _ _ _

open SigabaNeo.Lattices ZLattice

/-- Replace the unknown lattice normalizer with a certified upper bound.
The result uses elementary functions and a finite sum only. -/
def density (s : ℝ) (a : ℤ) (f : ℕ) : Option ℤ → ℝ≥0∞
  | none => 0
  | some z => ENNReal.ofReal (Real.exp (-Real.pi * ((z : ℝ) - a / 2 ^ f)^2 / s^2) /
      (s * (1 + 1/2^160)))

def gaussianUpper (t : Table) (s : ℝ) (a : ℤ) (f : ℕ) :=
  ∑ z ∈ insert none ((positions t.bins).image some),
    (capped t.bins 64 128 z - density s a f z)

private theorem density_bounds {s : ℝ} (hs : 8 ≤ s) (hp : 0 < s) (a : ℤ) (f : ℕ) (x : Option ℤ) :
    let μ := (CDT.roundIdeal hp a f).map some
    density s a f x ≤ μ x ∧ μ x ≤ ENNReal.ofReal (1/2^158) * μ x + density s a f x := by
  dsimp only
  cases x with
  | none => simp [density, PMF.map_apply]
  | some z =>
    rw [PMF.map_apply_of_injective _ (Option.some_injective ℤ)]
    have hn := Smoothing.shifted hs (CDT.center a f)
    rw [Smoothing.unit_covolume, div_one, Set.mem_Icc] at hn
    have hm := gaussianMass_pos (perp B0) s hp (CDT.center a f)
    have he : 0 ≤ (CDT.roundIdeal hp a f z).toReal := ENNReal.toReal_nonneg
    generalize hx : CDT.roundIdeal hp a f z = r at *
    have hr : r ≠ ⊤ := by rw [← hx]; exact PMF.apply_ne_top _ _
    have hval : r.toReal * gaussianMass (perp B0) s (CDT.center a f) =
        Real.exp (-Real.pi * ((z : ℝ) - a / 2 ^ f)^2 / s^2) := by
      rw [← hx, CDT.roundIdeal_apply, div_mul_cancel₀ _ hm.ne']
    rw [← ENNReal.ofReal_toReal hr, density, ← hval,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    constructor
    · apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hn.2 he)
    · apply ENNReal.ofReal_le_ofReal
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.1 he)
      nlinarith [mul_nonneg he hp.le]

/-- The finite expression is an upper bound within 2⁻¹⁵⁸ of the exact TV
distance, uniformly over all centers. The atom at none is included. -/
theorem TapeFormula.gaussian {t : Table} (ht : TapeFormula t) {s : ℝ} (hs : 8 ≤ s)
    (hp : 0 < s) (a : ℤ) (f : ℕ) :
    let μ := CDT.roundIdeal hp a f
    CloseTo ((BitString.uniformList FiniteSampler.width).map (FiniteSampler.sample t))
      (μ.map some) (gaussianUpper t s a f) ∧
    gaussianUpper t s a f ≤ finiteTV t.bins 64 128 μ + ENNReal.ofReal (1/2^158) := by
  let μ := (CDT.roundIdeal hp a f).map some
  let S := insert none ((positions t.bins).image some)
  let δ := ENNReal.ofReal (1/2^158)
  constructor
  · apply (ht.distance _ _).mpr
    exact Finset.sum_le_sum fun z _ => tsub_le_tsub_left (density_bounds hs hp a f z).1 _
  · have he (z : Option ℤ) : capped t.bins 64 128 z - density s a f z ≤
        capped t.bins 64 128 z - μ z + δ * μ z := by
      rw [tsub_le_iff_right, add_assoc]
      exact le_tsub_add.trans (add_le_add le_rfl (density_bounds hs hp a f z).2)
    refine (Finset.sum_le_sum (s := S) (fun z _ => he z)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_of_le_one_right' ((sum_le_tsum S).trans μ.tsum_coe.le))

structure TapeFormulas : Prop where
  grid : TapeFormula D.seed
  rounding : ∀ a, TapeFormula (D.rounding a)
  digit : ∀ v e d, TapeFormula (D.gadget v e d)

private theorem generated_formulas (h : Initialized P factors) (w : ScalarWidths P) :
    TapeFormulas (generated P factors h) := by
  refine ⟨tape_formula _ ?_, fun a => tape_formula _ ?_, fun v e d => tape_formula _ ?_⟩
  · change shift (seedParams factors) ≤ 64
    decide +kernel
  · refine (narrow_shift (h.rounding a) ?_).le.trans (Nat.zero_le 64)
    simp only [roundParams, w.rounding]
    norm_num [trapdoorStdDev, unit]
  · exact (narrow_shift (h.gadget v e d) (w.digit e)).le.trans (Nat.zero_le 64)

theorem small_formulas :
    TapeFormulas (generated smallProfile factors smallInitialized) :=
  generated_formulas _ _ small_widths

theorem noisy_formulas :
    TapeFormulas (generated noisyProfile factors noisyInitialized) :=
  generated_formulas _ _ noisy_widths

theorem calendar_formulas :
    TapeFormulas (generated calendarProfile factors calendarInitialized) :=
  generated_formulas _ _ calendar_widths

/-- The ideal comparison uses the untruncated Gaussian, without an
intermediate CDT. Width is in lattice units and center is a / 2^f. -/
def ScalarComparison (t : Table) {s : ℝ} (hp : 0 < s) (a : ℤ) (f : ℕ) : Prop :=
  let μ := CDT.roundIdeal hp a f
  CloseTo ((BitString.uniformList FiniteSampler.width).map (FiniteSampler.sample t))
    (μ.map some) (gaussianUpper t s a f) ∧
  gaussianUpper t s a f ≤ finiteTV t.bins 64 128 μ + ENNReal.ofReal (1/2^158)

structure GaussianTables : Prop where
  grid : ScalarComparison D.seed (show 0 < Real.sqrt (2 * Real.pi) * 2^48 by positivity) 0 64
  rounding : ∀ a, ScalarComparison (D.rounding a)
    (show 0 < Real.sqrt (2 * Real.pi) * P.roundingStd by have := P.roundingPos; positivity) a 64
  digit : ∀ v e d, ScalarComparison (D.gadget v e d) (GPV.positive P.gadget e)
    (GPV.center v 64 e d) 64

private theorem comparisons (ht : TapeFormulas D) (w : ScalarWidths P)
    (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e) : GaussianTables P D := by
  have hr : 2 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  constructor
  · exact ht.grid.gaussian (by linarith) _ 0 64
  · intro a
    apply (ht.rounding a).gaussian
    rw [w.rounding]
    exact Smoothing.rounding_width
  · exact fun v e d => (ht.digit v e d).gaussian (hw e) _ _ _

theorem small_gaussians :
    GaussianTables smallProfile (generated smallProfile factors smallInitialized) :=
  comparisons _ _ small_formulas small_widths small_gpv_width

theorem noisy_gaussians :
    GaussianTables noisyProfile (generated noisyProfile factors noisyInitialized) :=
  comparisons _ _ noisy_formulas noisy_widths noisy_gpv_width

theorem calendar_gaussians :
    GaussianTables calendarProfile (generated calendarProfile factors calendarInitialized) :=
  comparisons _ _ calendar_formulas calendar_widths calendar_gpv_width

/-- A numerical target on elementary finite expressions. The reserved
2⁻⁷² covers the canonical 128-bit CDT and its tails, including the grid. -/
structure GaussianChecks : Prop where
  grid : gaussianUpper D.seed (Real.sqrt (2 * Real.pi) * 2^48) 0 64 ≤
    ENNReal.ofReal (1/2^50 - 1/2^72)
  rounding : ∀ a, gaussianUpper (D.rounding a)
    (Real.sqrt (2 * Real.pi) * P.roundingStd) a 64 ≤ ENNReal.ofReal (1/2^50 - 1/2^72)
  digit : ∀ v e d, gaussianUpper (D.gadget v e d) (GPV.width P.gadget.s e)
    (GPV.center v 64 e d) 64 ≤ ENNReal.ofReal (1/2^50 - 1/2^72)

private theorem scalar_excess {t : Table} {s : ℝ} {hp : 0 < s} {a : ℤ}
    (h : ScalarComparison t hp a 64)
    (hn : gaussianUpper t s a 64 ≤ ENNReal.ofReal (1/2^50 - 1/2^72))
    (μ : PMF ℤ) (hm : CloseTo μ (CDT.roundIdeal hp a 64) (ENNReal.ofReal (1/2^72))) :
    excess t μ ≤ ENNReal.ofReal (1/2^50) := by
  have ht := h.1.mono hn
  rw [FiniteSampler.sample_law] at ht
  apply excess_of_draw
  apply (ht.trans (hm.symm.map some)).mono
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), sub_add_cancel]

open SamplerError

private theorem seed_scalar (S : Scheme p) (hg : S.seedStd = 2^48)
    (hc : S.seedCut = 24 * 2^48) (hk : S.bits = 128) :
    CloseTo (seedSpec S)
      (CDT.roundIdeal (show 0 < Real.sqrt (2 * Real.pi) * 2^48 by positivity) 0 64)
      (ENNReal.ofReal (1/2^72)) := by
  have hlo : 2 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hhi : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hw : 1 ≤ Real.sqrt (2 * Real.pi) * S.seedStd := by
    rw [hg]; push_cast; linarith
  have hcut : Real.sqrt (2 * Real.pi) * S.seedStd * Real.sqrt (64:ℕ) ≤ S.seedCut := by
    rw [hg, hc]; push_cast
    rw [show Real.sqrt 64 = 8 by norm_num [Real.sqrt_eq_iff_mul_self_eq]]
    linarith
  have he : integerNoise S.seedStd =
      CDT.roundIdeal (show 0 < Real.sqrt (2 * Real.pi) * 2^48 by positivity) 0 64 := by
    unfold integerNoise
    dsimp only
    rw [dite_eq_left (by linarith)]
    have ez : CDT.center 0 64 = 0 := by ext; simp [CDT.center]
    unfold gaussZ CDT.roundIdeal
    rw [ez]
    have hb : (discreteGaussian (perp B0) _ (show 0 < Real.sqrt (2 * Real.pi) * S.seedStd
        by linarith) 0 >>= fun a => pure (a : EuclideanSpace ℝ (Fin 1))) =
        (discreteGaussian (perp B0) _ (show 0 < Real.sqrt (2 * Real.pi) * S.seedStd
        by linarith) 0).map Subtype.val := rfl
    rw [hb, PMF.map_comp]
    have hs : Real.sqrt (2 * Real.pi) * (S.seedStd : ℝ) = Real.sqrt (2 * Real.pi) * 2^48 := by
      rw [hg]; push_cast; rfl
    generalize_proofs h₁ h₂
    exact congrArg (PMF.map (fun z : perp B0 => toInt (z : EuclideanSpace ℝ (Fin 1)) 0))
      (by congr 1)
  rw [← he]
  unfold seedSpec
  apply ((CDT.compile_tv _ _ _).trans (rejection_tv _ _ _)).mono
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _),
    ← ENNReal.ofReal_add (CDT.quant_nonneg _ _) ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  refine (add_le_add le_rfl (CDT.tail_le _ _ _ hw hcut)).trans ?_
  norm_num [CDT.quant, CDT.loss, hc, hk]

theorem gaussian_trials (h : Initialized P factors) (w : ScalarWidths P)
    (sur : Surrogate P) (tables : GaussianTables P (generated P factors h))
    (checks : GaussianChecks P (generated P factors h)) :
    Trials I P (generated P factors h) := by
  have hr (a : ℤ) : (IntegerTable.table _ (h.rounding a)).bins.shift = 0 := by
    refine narrow_shift (h.rounding a) ?_
    simp only [roundParams, w.rounding]
    norm_num [trapdoorStdDev, unit]
  refine ⟨⟨WhiteGrid.rejection.trans (ENNReal.ofReal_le_ofReal (by norm_num)),
    fun a => (unit_rate _ (hr a)).le.trans bot_le,
    fun v e d => (unit_rate _ (narrow_shift (h.gadget v e d) (w.digit e))).le.trans bot_le⟩,
    scalar_excess tables.grid checks.grid _ (seed_scalar _ (by simp [scheme, h.grid])
      sur.seed sur.cdtBits), ?_, ?_⟩
  · intro a
    rw [h.precision]
    refine scalar_excess (tables.rounding a) (checks.rounding a) _ ?_
    have hb : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    apply (CDT.round_tv _ _ _ _ _ 64 ?_ ?_).mono
    · apply ENNReal.ofReal_le_ofReal
      norm_num [sur.roundRadius, sur.cdtBits, CDT.quant, CDT.loss]
    · simp only [scheme, sur.rounding]
      linarith [Smoothing.rounding_width]
    · simp only [scheme, sur.rounding, sur.roundRadius]
      norm_num at hb
      norm_num [trapdoorStdDev, show Real.sqrt 64 = 8 by norm_num [Real.sqrt_eq_iff_mul_self_eq]]
      linarith
  · intro v e d
    unfold finiteDigit
    rw [h.precision]
    refine scalar_excess (tables.digit v e d) (checks.digit v e d) _ ?_
    apply (CDT.round_tv _ _ _ _ _ _ (P.gadget.hw e) (P.gadget.hc e)).mono
    apply ENNReal.ofReal_le_ofReal
    norm_num [sur.digitRadius, sur.cdtBits, sur.digitPower, CDT.quant, CDT.loss]

theorem trials_iff (h : Initialized P factors) (w : ScalarWidths P) :
    Trials I P (generated P factors h) ↔ FiniteChecks I P (generated P factors h) := by
  let T := generated P factors h
  have hs : T.seed.bins.shift ≤ 64 := by
    change shift (seedParams factors) ≤ 64
    decide +kernel
  have hr (a : ℤ) : (T.rounding a).bins.shift = 0 := by
    refine narrow_shift (h.rounding a) ?_
    simp only [roundParams, w.rounding]
    norm_num [trapdoorStdDev, unit]
  have hd (v e d) : (T.gadget v e d).bins.shift = 0 :=
    narrow_shift (h.gadget v e d) (w.digit e)
  have hg := excess_eq T.seed hs (seedSpec (scheme I P))
  have ha (a : ℤ) := excess_eq (T.rounding a) ((hr a).le.trans (Nat.zero_le 64))
    (CDT.roundDraw (scheme I P).pos a P.gadget.f P.roundCut P.gadget.k)
  have hb (v e d) := excess_eq (T.gadget v e d) ((hd v e d).le.trans (Nat.zero_le 64))
    (finiteDigit P v e d)
  constructor
  · intro t
    exact ⟨hg.ge.trans t.gridMass, fun a => (ha a).ge.trans (t.roundMass a),
      fun v e d => (hb v e d).ge.trans (t.digitMass v e d)⟩
  · intro t
    refine ⟨⟨WhiteGrid.rejection.trans (ENNReal.ofReal_le_ofReal (by norm_num)),
      fun a => (unit_rate _ (hr a)).le.trans bot_le,
      fun v e d => (unit_rate _ (hd v e d)).le.trans bot_le⟩, hg.le.trans t.grid,
      fun a => (ha a).le.trans (t.rounding a), fun v e d => (hb v e d).le.trans (t.digit v e d)⟩

/-- Changing the comparison law preserves every fixed tape, including failures. -/
theorem reference_independent (μ : PMF (Column p)) :
    FiniteSampler.column I { P with reference := fun _ => μ } D = FiniteSampler.column I P D := rfl

variable [NeZero p.q]

/-- A comparison may use a trapdoor-dependent reference. A constant override
suffices for comparison at one fixed input. -/
theorem column_comparison (h : Initialized P factors) (w : ScalarWidths P) (s : Surrogate P)
    (t : FiniteChecks I P (generated P factors h)) (μ : PMF (Column p))
    (a : Analytic I { P with reference := fun _ => μ }) :
    CloseTo (FiniteSampler.column I P (generated P factors h)).law
      ((ideal I P.ok).map some) (ENNReal.ofReal (bound p)) := by
  let Q := { P with reference := fun _ => μ }
  have sq : Surrogate Q := ⟨s.whiteGrid, s.seed, s.cdtBits, s.roundRadius, s.roundPower,
    s.digitRadius, s.digitPower, s.rounding⟩
  have tp := (trials_iff I P h w).mpr t
  have tq : Trials I Q (generated P factors h) :=
    ⟨tp.toRates, tp.gridMass, tp.roundMass, tp.digitMass⟩
  rw [← reference_independent I P _ μ]
  exact FiniteSampler.column_tv I Q _ sq tq a

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV
