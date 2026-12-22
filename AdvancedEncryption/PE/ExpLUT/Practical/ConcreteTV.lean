import PE.ExpLUT.Practical.BlockSampler
import PE.ExpLUT.Practical.ConcreteRange
import PE.ExpLUT.Practical.ConcreteSpectral
import Mathlib.Logic.Equiv.Option
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
Numerical error budgets for one preimage column. The 128-bit canonical
CDT is a comparison law only. The block implementation uses 64-bit words.
The single-trial and continuous-law conditions below are proof obligations,
not measurements or assertions that the supplied factors satisfy them.
-/
namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV

open PreimageSampling SpectralSampler BlockSampler Cslib.Probability
open SigabaNeo.Lattices SamplerError
open scoped ENNReal
noncomputable section

private theorem splitOption {α : Type} (f : Option α → ℝ≥0∞) :
    ∑' x, f x = f none + ∑' x, f (some x) := by
  rw [← (Equiv.optionEquivSumPUnit.{0, _} α).symm.tsum_eq f]
  rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  simp [add_comm]

def ε : ℝ := 1 / 2^48
def cap : ℝ := (1 / 2)^128
def rate (t : Table) := CDT.Block.count t.bins 64 none
def success (t : Table) (z : ℤ) := CDT.Block.count t.bins 64 (some z)

/-- Positive excess of the subprobability mass of successful triples
over the reference, scaled to the same total. No summand outside the
finite output set can contribute. -/
def excess (t : Table) (μ : PMF ℤ) : ℝ≥0∞ :=
  ∑' z, (success t z - μ z * ∑' x, success t x)

/-- The capped TV, including its abort atom, bounds the positive excess
of just one trial. This direction needs no a priori rejection estimate. -/
theorem excess_of_draw (t : Table) (μ : PMF ℤ) {δ : ℝ≥0∞}
    (h : CloseTo (draw t) (μ.map some) δ) : excess t μ ≤ δ := by
  let m := CDT.Block.multiplier t.bins 64 128
  have hm : 1 ≤ m := by
    unfold m CDT.Block.multiplier
    rw [Finset.sum_range_succ', pow_zero]
    exact le_add_self
  have ht : m ≠ ⊤ := by
    unfold m CDT.Block.multiplier
    apply ENNReal.sum_ne_top.mpr
    intro i _
    rw [← CDT.Block.trial_apply]
    exact ENNReal.pow_ne_top (PMF.apply_ne_top _ _)
  have tot : draw t none + (∑' x, success t x) * m = 1 := by
    have e := (draw t).tsum_coe
    rw [splitOption] at e
    rw [← ENNReal.tsum_mul_right]
    simpa only [draw, CDT.Block.accepted, success, m] using e
  have term (z : ℤ) :
      success t z - μ z * (∑' x, success t x) ≤
        μ z * draw t none + (draw t (some z) - μ z) := by
    refine (le_mul_of_one_le_right zero_le hm).trans ?_
    rw [ENNReal.sub_mul (fun _ _ => ht), tsub_le_iff_right,
      show success t z * m = draw t (some z) from (CDT.Block.accepted _ _ _ _).symm,
      add_right_comm, mul_assoc (μ z), ← mul_add, tot, mul_one]
    exact le_add_tsub
  rw [closeTo_iff_tsum_tsub_le, splitOption] at h
  simp only [PMF.map_apply_of_injective _ (Option.some_injective ℤ),
    show μ.map some none = 0 by simp [PMF.map_apply], tsub_zero] at h
  refine (tsum_le_tsum term).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact h

theorem unit_rate (t : Table) (h : t.bins.shift = 0) : rate t = 0 := by
  simp [rate, CDT.Block.count, CDT.Block.attempt, h]

theorem draw_abort (t : Table) (h : rate t ≤ ENNReal.ofReal (1/2)) :
    draw t none ≤ ENNReal.ofReal cap := by
  rw [draw, CDT.Block.abort, cap, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
  exact pow_le_pow_left' h 128

private theorem multiplier_le (t : Table) (h : rate t ≤ ENNReal.ofReal (1/2)) (n : ℕ) :
    CDT.Block.multiplier t.bins 64 n ≤ 2 := by
  unfold CDT.Block.multiplier
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum]
    refine (add_le_add_left (mul_le_mul' h ih) _).trans ?_
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

theorem discrepancy_le (t : Table) (μ : PMF ℤ)
    (h : rate t ≤ ENNReal.ofReal (1/2)) (e : excess t μ ≤ ENNReal.ofReal (1/2^50)) :
    discrepancy t μ ≤ ENNReal.ofReal ε := by
  apply (CDT.Block.tv_iff _ _ _ _ _).mp
  rw [closeTo_iff_tsum_tsub_le, splitOption]
  let m := CDT.Block.multiplier t.bins 64 128
  have total : (∑' x, success t x) * m ≤ 1 := by
    have hsum := (draw t).tsum_coe
    rw [splitOption] at hsum
    rw [← ENNReal.tsum_mul_right]
    simpa only [draw, CDT.Block.accepted, success, m] using
      (le_add_self.trans hsum.le : (∑' z, draw t (some z)) ≤ 1)
  have bound (z : ℤ) : draw t (some z) - μ.map some (some z) ≤
      (success t z - μ z * ∑' x, success t x) * m := by
    rw [PMF.map_apply_of_injective μ (Option.some_injective ℤ)]
    rw [draw, CDT.Block.accepted]
    change success t z * m - μ z ≤ _
    rw [tsub_le_iff_right]
    refine (mul_le_mul_left (le_tsub_add : success t z ≤
      success t z - μ z * (∑' x, success t x) + μ z * (∑' x, success t x)) m).trans ?_
    rw [add_mul, mul_assoc (μ z)]
    exact add_le_add le_rfl (mul_le_of_le_one_right' total)
  refine (add_le_add (tsub_le_self.trans (draw_abort t h)) (tsum_le_tsum bound)).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (add_le_add le_rfl (mul_le_mul' e (multiplier_le t h 128))).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by unfold cap; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [ε, cap]

variable {α β : Type}

private theorem map_none (a : PMF (Option α)) (f : α → β) :
    a.map (Option.map f) none = a none := by
  rw [PMF.map_apply, splitOption]
  simp

private theorem proceed_none (a : PMF (Option α)) (f : α → PMF (Option β))
    {δ : ℝ≥0∞} (h : ∀ x, f x none ≤ δ) :
    proceed a f none ≤ a none + δ := by
  rw [proceed, PMF.bind_apply, splitOption]
  simp only [Option.elim, PMF.pure_apply_self, mul_one]
  refine add_le_add le_rfl ((tsum_le_tsum (fun x => mul_le_mul_right (h x) (a (some x)))).trans ?_)
  rw [ENNReal.tsum_mul_right]
  have ht := a.tsum_coe
  rw [splitOption] at ht
  exact mul_le_of_le_one_left' (le_add_self.trans ht.le)

theorem independent_none {ι : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    [Inhabited α] (a : ι → PMF (Option α)) {δ : ℝ≥0∞} (h : ∀ i, a i none ≤ δ) :
    independent a none ≤ Fintype.card ι * δ := by
  classical
  let fill (x : Option α) := some (x.getD default)
  have he (i : ι) : CloseTo (a i) ((a i).map fill) δ := by
    rw [closeTo_iff_tsum_tsub_le, splitOption]
    have hz (x : α) : a i (some x) - (a i).map fill (some x) = 0 := by
      apply tsub_eq_zero_of_le
      rw [PMF.map_apply, splitOption]
      refine le_add_self.trans' ?_
      simp [fill]
    simp_rw [hz, tsum_zero, add_zero]
    exact tsub_le_self.trans (h i)
  have ht := (closeTo_pi a (fun i => (a i).map fill) (fun _ => δ) he).map gather
  rw [PMF.pi_map a (fun _ => fill), PMF.map_comp] at ht
  have hm := ht {none}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.map_apply (gather ∘ _)] at hm
  simpa [independent, Function.comp_def, gather, fill] using hm

variable {p : Params} (I : Input p) (P : Profile p) (D : Tables p)

structure Rates (ρ : ℝ) : Prop where
  seed : rate D.seed ≤ ENNReal.ofReal ρ
  rounding : ∀ a, rate (D.rounding a) ≤ ENNReal.ofReal ρ
  digit : ∀ v e d, rate (D.gadget v e d) ≤ ENNReal.ofReal ρ

variable {ρ : ℝ} (hρ : 0 ≤ ρ)

include hρ in
private theorem trial_cap (t : Table) (h : rate t ≤ ENNReal.ofReal ρ) :
    draw t none ≤ ENNReal.ofReal (ρ^128) := by
  rw [draw, CDT.Block.abort, ENNReal.ofReal_pow hρ]
  exact pow_le_pow_left' h 128

include hρ in
private theorem steps_none (h : Rates D ρ) (v : Compact.R p)
    (es : List (GPV.Event p)) (d : Draws p) :
    gSteps D v es d none ≤ es.length * ENNReal.ofReal (ρ^128) := by
  induction es generalizing d with
  | nil => simp [gSteps]
  | cons e es ih =>
    rw [gSteps, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (proceed_none _ _ (fun z => ih (GPV.write e d z))).trans
      (add_le_add (trial_cap hρ _ (h.digit _ _ _)) le_rfl)

/-- Number of one-dimensional calls per completed one-row draw. -/
def calls (p : Params) := p.mB * p.n + p.mB * p.n + p.n * p.tau

variable [NeZero p.q]

include hρ in
private theorem perturb_none (S : Scheme p) (h : Rates D ρ) :
    perturbation D S none ≤ S.d * ENNReal.ofReal (ρ^128) + (p.mB * p.n : ℕ) * ENNReal.ofReal (ρ^128) := by
  let _ := S.hm
  rw [← Fintype.card_fin S.d, show p.mB * p.n = Fintype.card (Coordinate p) by
    simp [Coordinate, Params.mB]]
  unfold perturbation
  refine (proceed_none _ _ (δ := Fintype.card (Coordinate p) * ENNReal.ofReal (ρ^128)) ?_).trans
    (add_le_add (independent_none _ ?_) le_rfl)
  · intro x
    rw [map_none]
    apply independent_none
    intro i
    rw [map_none]
    exact trial_cap hρ _ (h.rounding _)
  · intro i
    rw [map_none]
    exact trial_cap hρ _ h.seed

include hρ in
/-- Only one-trial rejection bounds are needed, even for adaptive GPV digits.
This counts table aborts. Arithmetic failure and external tape exhaustion
are outside the PMF. -/
theorem output_at_rate (h : Rates D ρ) :
    output I P D none ≤ ENNReal.ofReal (calls p * ρ^128) := by
  rw [output, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    calls, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  refine (proceed_none _ _ (δ := (p.n * p.tau : ℕ) * ENNReal.ofReal (ρ^128)) ?_).trans
    (add_le_add (perturb_none D hρ (scheme I P) h) le_rfl)
  intro y
  rw [map_none, ← GPV.schedule_length P.ok]
  exact steps_none D hρ h _ _ _

theorem output_abort (h : Rates D (1/2)) :
    output I P D none ≤ ENNReal.ofReal (calls p * cap) :=
  output_at_rate I P D (by norm_num : (0:ℝ) ≤ 1/2) h

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩
local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem smallNoisy_abort (I : Input smallNoisy) (P : Profile smallNoisy)
    (D : Tables smallNoisy) (h : Rates D (1/2)) :
    output I P D none ≤ ENNReal.ofReal (1 / 2^115) := by
  apply (output_abort I P D h).trans
  apply ENNReal.ofReal_le_ofReal
  change (5040 : ℕ) * cap ≤ _
  norm_num [cap]

theorem calendar_abort (I : Input calendar) (P : Profile calendar)
    (D : Tables calendar) (h : Rates D (1/2)) :
    output I P D none ≤ ENNReal.ofReal (1 / 2^103) := by
  apply (output_abort I P D h).trans
  apply ENNReal.ofReal_le_ofReal
  change (20316160 : ℕ) * cap ≤ _
  norm_num [cap]

open BlockSampler.IntegerTable

theorem narrow_rate (A : Parameters) (h : Valid A) (hs : A.sigma < 8 * unit) :
    rate (table A h) ≤ ENNReal.ofReal (3/10) := by
  have hl : A.sigma / unit < 8 := (Nat.div_lt_iff_lt_mul (by unfold unit; positivity)).mpr hs
  rw [unit_rate _ (show (table A h).bins.shift = 0 by simp [table, shift, hl])]
  exact bot_le

omit [NeZero p.q] in
/-- All non-grid tables have unit step. Only a single bound for the fixed
white grid remains, independent of centers, syndromes and adaptive digits. -/
theorem generated_rates (w : Factors) (h : Initialized P w) (hf : ConcreteSpectral.Widths P)
    (hp : p = smallNoisy ∨ p = calendar)
    (grid : rate (table (seedParams w) h.seed) ≤ ENNReal.ofReal (3/10)) :
    Rates (generated P w h) (3/10) := by
  refine ⟨grid, fun a => narrow_rate _ (h.rounding a) ?_,
    fun v e d => narrow_rate _ (h.gadget v e d) ?_⟩
  · simp only [roundParams, hf.2.1]
    norm_num [trapdoorStdDev, unit]
  · change gadgetSigma P e < 8 * unit
    rcases hp with rfl | rfl
    · exact (ConcreteRange.small_widths P (by
        rw [hf.2.2]
        norm_num [smallNoisy, small, trapdoorStdDev, unit]) e).2
    · exact (ConcreteRange.calendar_widths P (by
        rw [hf.2.2]
        norm_num [calendar, trapdoorStdDev, unit]) e).2

theorem generated_abort_of_grid (w : Factors) (h : Initialized P w) (hf : ConcreteSpectral.Widths P)
    (hp : p = smallNoisy ∨ p = calendar)
    (grid : rate (table (seedParams w) h.seed) ≤ ENNReal.ofReal (3/10)) :
    output I P (generated P w h) none ≤
      ENNReal.ofReal (if p.n = 16 then 1 / 2^210 else 1 / 2^198) := by
  apply (output_at_rate I P _ (by norm_num : (0:ℝ) ≤ 3/10) (generated_rates P w h hf hp grid)).trans
  apply ENNReal.ofReal_le_ofReal
  rcases hp with rfl | rfl <;> norm_num [calls, Params.mB, smallNoisy, small, calendar]

/-- The surrogate can have many more bits than the block sampler.
This avoids charging 2^48-wide grid bins against a 64-bit canonical CDT. -/
structure Surrogate : Prop where
  whiteGrid : P.grid = 48
  seed : P.seedCut = 24 * 2^48
  cdtBits : P.gadget.k = 128
  roundRadius : P.roundCut = 128
  roundPower : P.tailIndex = 64
  digitRadius : P.gadget.c = 512
  digitPower : P.gadget.M = 64
  rounding : P.roundingStd = trapdoorStdDev

private theorem width_interval : 2 ≤ Real.sqrt 2 * Real.sqrt Real.pi ∧ Real.sqrt 2 * Real.sqrt Real.pi ≤ 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three]),
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩⟩

omit [NeZero p.q] in
theorem seed_bound (h : Surrogate P) :
    seedError (scheme I P) ≤ (p.mB * p.n : ℕ) * (1/2^72 : ℝ) := by
  have h₁ : 1 ≤ Real.sqrt (2 * Real.pi) * ((2^48 : ℚ) : ℝ) := by
    norm_num
    linarith [width_interval.1]
  have h₂ : Real.sqrt (2 * Real.pi) * ((2^48 : ℚ) : ℝ) * Real.sqrt (64 : ℕ) ≤
      ((24 * 2^48 : ℕ) : ℝ) := by
    norm_num [show Real.sqrt 64 = 8 by rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]]
    linarith [width_interval.2]
  simp only [seedError, scheme, h.whiteGrid, h.seed, h.cdtBits]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (add_le_add le_rfl (CDT.tail_le _ _ _ h₁ h₂)).trans ?_
  norm_num [CDT.quant, CDT.loss]

omit [NeZero p.q] in
theorem round_bound (h : Surrogate P) :
    roundingError (scheme I P) ≤ (p.mB * p.n : ℕ) * (1/2^119 : ℝ) := by
  simp only [roundingError, scheme, h.roundRadius, h.cdtBits, h.roundPower]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  norm_num [CDT.quant, CDT.loss]

omit [NeZero p.q] in
theorem digit_bound (h : Surrogate P) :
    GPV.error P.gadget ≤ (p.n * p.tau : ℕ) * (1/2^117 : ℝ) := by
  rw [GPV.error, h.digitRadius, h.cdtBits, h.digitPower]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  norm_num [CDT.quant, CDT.loss]

omit [NeZero p.q] in
theorem gpv_cdt_tv (h : Surrogate P) (v : Compact.R p) :
    CloseTo (sampleG P.ok (GPV.transcript P.gadget) v) (sampleG P.ok (GPV.reference P.gadget) v)
      (ENNReal.ofReal ((p.n * p.tau : ℕ) * (1/2^117 : ℝ))) :=
  (GPV.sampleG_tv P.gadget P.ok v).mono (ENNReal.ofReal_le_ofReal (digit_bound P h))

structure Trials : Prop extends Rates D (1/2) where
  gridMass : excess D.seed (seedSpec (scheme I P)) ≤ ENNReal.ofReal (1/2^50)
  roundMass : ∀ a, excess (D.rounding a)
    (CDT.roundDraw (scheme I P).pos a P.gadget.f P.roundCut P.gadget.k) ≤ ENNReal.ofReal (1/2^50)
  digitMass : ∀ v e d, excess (D.gadget v e d) (finiteDigit P v e d) ≤ ENNReal.ofReal (1/2^50)

theorem table_tv (h : Trials I P D) :
    CloseTo (output I P D) ((impl I (scheme I P)).map some) (ENNReal.ofReal (calls p * ε)) := by
  apply (output_tv I P D
    (fun a => discrepancy_le _ _ (h.rounding a) (h.roundMass a))
    (fun v e d => discrepancy_le _ _ (h.digit v e d) (h.digitMass v e d))).mono
  rw [overhead, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, calls,
    Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  exact add_le_add (add_le_add (mul_le_mul_right (discrepancy_le _ _ h.seed h.gridMass) _)
    le_rfl) le_rfl

/-- Analytic estimates still needed. Uniform syndrome mass is expressed
relative to a common unit u, normally the reciprocal syndrome count. -/
structure Analytic : Prop where
  stability : CloseTo (untruncated (scheme I P)) (P.reference I.T) (ENNReal.ofReal ε)
  gadget : ∀ v, CloseTo (sampleG P.ok (GPV.reference P.gadget) v)
    (idealG (gadgetBase (scheme I P)) (gadget_nonempty (scheme I P)) v) (ENNReal.ofReal ε)
  masses : ∃ u : ℝ≥0∞,
    (∀ v, (gadgetBase (scheme I P)).toOuterMeasure (gFiber v) ≤ ENNReal.ofReal (1+ε) * u) ∧
    ENNReal.ofReal (1-ε) * u ≤ (targetBase p).toOuterMeasure (fiber I) ∧
    ∀ x ∈ fiber I, ENNReal.ofReal (1-ε) * targetBase p x ≤
      convolution I.T (P.reference I.T) (gadgetBase (scheme I P)) x

private theorem compare_mass {u b c t : ℝ≥0∞}
    (hb : ENNReal.ofReal (1-ε) * u ≤ b) (hc : ENNReal.ofReal (1-ε) * t ≤ c) :
    ENNReal.ofReal (1-3*ε) * (t * b⁻¹) ≤ c * (ENNReal.ofReal (1+ε) * u)⁻¹ := by
  refine (mul_le_mul_right (mul_le_mul_right (ENNReal.inv_le_inv.mpr hb) _) _).trans ?_
  refine le_trans ?_ (mul_le_mul_left hc _)
  rw [ENNReal.mul_inv, ENNReal.mul_inv]
  all_goals try exact Or.inl ENNReal.ofReal_ne_top
  all_goals try exact Or.inl (ENNReal.ofReal_pos.mpr (by norm_num [ε])).ne'
  have h : ENNReal.ofReal (1-3*ε) * (ENNReal.ofReal (1-ε))⁻¹ ≤
      ENNReal.ofReal (1-ε) * (ENNReal.ofReal (1+ε))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num [ε]),
      ← ENNReal.ofReal_inv_of_pos (by norm_num [ε]),
      ← ENNReal.ofReal_mul (by norm_num [ε]), ← ENNReal.ofReal_mul (by norm_num [ε])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [ε])
  convert mul_le_mul_left h (t * u⁻¹) using 1 <;> ring

private def budget : Budget where
  modulus _ := ε
  monotone _ _ _ := le_rfl
  nonneg _ := by norm_num [ε]
  gadget := GPV.error P.gadget + ε
  gadget_nonneg := add_nonneg (GPV.error_nonneg _) (by norm_num [ε])
  smoothing := 3 * ε
  smoothing_nonneg := by norm_num [ε]

private theorem evidence (h : Surrogate P) (a : Analytic I P) :
    Evidence I (scheme I P) (budget P) := by
  refine ⟨?_, ?_, a.stability, gadget_transfer (scheme I P) (budget P) P.gadget rfl
    (by norm_num [ε] : 0 ≤ ε) le_rfl a.gadget, ?_⟩
  · simp only [scheme, h.rounding]
    norm_num [trapdoorStdDev]
    linarith [width_interval.1]
  · simp only [scheme, h.rounding, h.roundPower, h.roundRadius]
    norm_num [trapdoorStdDev, show Real.sqrt 64 = 8 by rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]]
    linarith [width_interval.2]
  · obtain ⟨u, hu, hb, hc⟩ := a.masses
    exact ⟨_, hu, fun x hx => compare_mass hb (hc x hx)⟩

def bound (p : Params) : ℝ :=
  calls p * ε + ((p.mB * p.n : ℕ) * (1/2^72 : ℝ) +
    (p.mB * p.n : ℕ) * (1/2^119 : ℝ) + ε + ((p.n * p.tau : ℕ) * (1/2^117 : ℝ) + ε) + 3 * ε)

theorem full_tv (h : Surrogate P) (t : Trials I P D) (a : Analytic I P) :
    CloseTo (output I P D) ((ideal I P.ok).map some) (ENNReal.ofReal (bound p)) := by
  have hm := statistical_transfer I (scheme I P) (budget P) (evidence I P h a) le_rfl
  apply ((table_tv I P D t).trans (hm.map some)).mono
  rw [bound, ENNReal.ofReal_add (by unfold ε; positivity) (by unfold ε; positivity)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (add_le_add
    (add_le_add (add_le_add (add_le_add (seed_bound I P h) (round_bound I P h)) le_rfl)
      (add_le_add (digit_bound P h) le_rfl)) le_rfl))

theorem smallNoisy_tv (I : Input smallNoisy) (P : Profile smallNoisy)
    (D : Tables smallNoisy) (h : Surrogate P) (t : Trials I P D) (a : Analytic I P) :
    CloseTo (output I P D) ((ideal I P.ok).map some) (ENNReal.ofReal (1 / 2^35)) := by
  apply (full_tv I P D h t a).mono
  apply ENNReal.ofReal_le_ofReal
  norm_num [bound, calls, ε, Params.mB, smallNoisy, small]

theorem calendar_tv (I : Input calendar) (P : Profile calendar)
    (D : Tables calendar) (h : Surrogate P) (t : Trials I P D) (a : Analytic I P) :
    CloseTo (output I P D) ((ideal I P.ok).map some) (ENNReal.ofReal (1 / 2^23)) := by
  apply (full_tv I P D h t a).mono
  apply ENNReal.ofReal_le_ofReal
  norm_num [bound, calls, ε, Params.mB, calendar]

open SigabaNeo.Foundations

theorem smallNoisy_failure (I : Input smallNoisy) (P : Profile smallNoisy)
    (D : Tables smallNoisy) (h : Surrogate P) (t : Trials I P D) (a : Analytic I P)
    (fail : Option (Column smallNoisy) → Prop) :
    prob (output I P D) fail ≤ prob ((ideal I P.ok).map some) fail + 1 / 2^35 :=
  failure_probability_le fail (by norm_num) (smallNoisy_tv I P D h t a)

theorem calendar_failure (I : Input calendar) (P : Profile calendar)
    (D : Tables calendar) (h : Surrogate P) (t : Trials I P D) (a : Analytic I P)
    (fail : Option (Column calendar) → Prop) :
    prob (output I P D) fail ≤ prob ((ideal I P.ok).map some) fail + 1 / 2^23 :=
  failure_probability_le fail (by norm_num) (calendar_tv I P D h t a)

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV
