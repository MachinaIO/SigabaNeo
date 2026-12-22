import PE.ExpLUT.Practical.ColumnRetry
import PE.ExpLUT.Practical.StabilityChecks

/-! Whole-column KeyGen budgets for a 63/64 spectral margin. The center
and covariance allowances are deterministic, before the choice of any
tape or syndrome. These results do not use the strict linearization. -/
namespace AdvancedEncryption.ExpLUT.Practical.ColumnRetry
open Cslib Cslib.Probability Compact PreimageSampling BlockSampler FinitePE Extension
open SpectralSampler ConcreteTV AnchorTail Stability
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

variable {p : Params} [NeZero p.q]

/-- A certificate on a single trapdoor. The source estimates depend on
the trapdoor alone, so one choice of zero public row and target suffices. -/
structure Sources (T : Trap p) (P : SpectralSampler.Profile p) (u : Accuracy) (N : ℕ) : Prop where
  domain : Stability.Domain ⟨0,T,0⟩ P
  bounds : ∃ γ s, SourceBounds ⟨0,T,0⟩ P u N γ s

omit [NeZero p.q] in
theorem sources_at (T : Trap p) (P : SpectralSampler.Profile p) (u : Accuracy) (N : ℕ)
    {γ s : ℝ} (h : SourceBounds ⟨0,T,0⟩ P u N γ s) (a : Left p) (v : Compact.R p) :
    SourceBounds ⟨a,T,v⟩ P u N γ s := by
  exact ⟨⟨h.margin.pos, h.margin.bottom_pos, h.margin.coeff, h.margin.bound, h.margin.gap,
    h.margin.precision⟩,
    h.online, h.offline⟩

theorem margin_reliable (T : Trap p) (P : SpectralSampler.Profile p) (D : Tables p)
    {N : ℕ} (sz : Sizes P N) (hd : Stability.Domain ⟨0,T,0⟩ P)
    (hn : p.tau * p.n ≤ 2^24)
    (hg : ∀ I : Input p, GadgetDensity I P (Gadget.uniformMass p))
    {δ t : ℝ} (h : AnchorTail.charge p + ENNReal.ofReal t ≤ ENNReal.ofReal δ)
    (htv : ∀ a v, CloseTo (FiniteSampler.column (p := p) ⟨a,T,v⟩ P D).law
      ((ideal ⟨a,T,v⟩ P.ok).map some) (ENNReal.ofReal t)) : Reliable T P D δ := by
  intro a v
  let I : Input p := ⟨a,T,v⟩
  have hb := Convolution.variance_pos (Convolution.sigma_pos P)
  have hp := Convolution.variance_pos P.gadgetPos
  have hq := Convolution.comparison I P (by rw [← Convolution.cov_eq]; exact margin_pos hb hd)
    (margin_wide hb hp sz.gadget hd) hn
  have hf := flat_of_convolution I (Convolution.projected P)
    (u := Gadget.uniformMass p) ⟨(hg I).lower, (hg I).upper⟩ hq
  rw [← FiniteSampler.column_law]
  exact ((htv a v _).trans (add_le_add_left (ideal_failure I P.ok hf) _)).trans h

theorem failure_64 (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p)
    (F : BP p) (K : PK p) (T : Trap p) {a : Extension.Profile} (hm : Matches p a)
    {δ : ℝ} (hw : p.W ≤ 256) (hδ : δ ≤ 1/5) (h : Reliable T P D δ) :
    law H P D 64 F K T a none ≤ ENNReal.ofReal (1/2^128) := by
  refine (failure H P D 64 F K T hm h).trans ?_
  have hl : (p.W : ℝ≥0∞) ≤ ENNReal.ofReal 256 := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hw)
  refine le_trans (add_le_add le_rfl (mul_le_mul' hl
    (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hδ) 64))) ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_margin_reliable (T : Trap small) (h : Sources T smallProfile compactAllowance 140000) :
    Reliable T smallProfile (generated smallProfile FinitePE.factors smallInitialized) (1/72) := by
  refine margin_reliable T _ _ small_sizes h.domain (by decide +kernel) small_density
    (t := 1/2^15) ?_ ?_
  · rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [Params.mB, small]
  · obtain ⟨γ,s,hs⟩ := h.bounds
    intro a v
    exact small_budget ⟨a,T,v⟩ h.domain (sources_at _ _ _ _ hs a v)

theorem small_margin_abort (K : PK small) (T : Trap small) (F : BP small)
    (h : Sources T smallProfile compactAllowance 140000) :
    law small_fits smallProfile (generated smallProfile FinitePE.factors smallInitialized)
      23 F K T short none ≤ ENNReal.ofReal (1/2^128) :=
  failure_23 small_fits smallProfile (generated smallProfile FinitePE.factors smallInitialized)
    F K T small_matches (by decide +kernel) le_rfl (small_margin_reliable T h)

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_margin_reliable (T : Trap smallNoisy) (h : Sources T noisyProfile compactAllowance 140000) :
    Reliable T noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized) (1/72) := by
  refine margin_reliable T _ _ noisy_sizes h.domain (by decide +kernel) noisy_density
    (t := 1/2^15) ?_ ?_
  · rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [Params.mB, smallNoisy, small]
  · obtain ⟨γ,s,hs⟩ := h.bounds
    intro a v
    exact noisy_budget ⟨a,T,v⟩ h.domain (sources_at _ _ _ _ hs a v)

theorem noisy_margin_abort (K : PK smallNoisy) (T : Trap smallNoisy) (F : BP smallNoisy)
    (h : Sources T noisyProfile compactAllowance 140000) :
    law noisy_fits noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized)
      23 F K T short none ≤ ENNReal.ofReal (1/2^128) :=
  failure_23 noisy_fits noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized)
    F K T noisy_matches (by decide +kernel) le_rfl (noisy_margin_reliable T h)

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_margin_reliable (T : Trap calendar) (h : Sources T calendarProfile calendarAllowance 35000000) :
    Reliable T calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized) (1/5) := by
  refine margin_reliable T _ _ calendar_sizes h.domain (by decide +kernel) calendar_density
    (t := 1/6) ?_ ?_
  · rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [Params.mB, calendar]
  · obtain ⟨γ,s,hs⟩ := h.bounds
    intro a v
    exact calendar_budget ⟨a,T,v⟩ h.domain (sources_at _ _ _ _ hs a v)

theorem calendar_margin_abort (K : PK calendar) (T : Trap calendar) (F : BP calendar)
    (h : Sources T calendarProfile calendarAllowance 35000000) :
    law calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized)
      64 F K T long none ≤ ENNReal.ofReal (1/2^128) :=
  failure_64 calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized)
    F K T calendar_matches (by decide +kernel) le_rfl (calendar_margin_reliable T h)

def calendar64 : Core calendar :=
  core calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized) 64 long

theorem calendar64_layout :
    calendar64.keyGen.coinCount = 171807835422720 * 64 ∧
    columnBits calendar = 7801405440 * 64 ∧
    ∀ c : ℕ, Extension.offset (slots calendar) (region calendar 64) 0 (c+1) =
      (136616148467712 + c*8797921738752) * 64 := by
  change allocation calendar 64 = _ ∧ _ ∧ _
  have hc : columnBits calendar = 7801405440 * 64 := by decide +kernel
  rw [allocation, region, slots, calendar_slots, hc]
  refine ⟨by decide +kernel,rfl,?_⟩
  intro c
  simp only [Extension.offset, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, calSlots, width,
    show calendar.W = 256 from rfl]
  ring

#print axioms sources_at
#print axioms margin_reliable
#print axioms failure_64
#print axioms small_margin_abort
#print axioms noisy_margin_abort
#print axioms calendar_margin_abort
#print axioms calendar64_layout
end
end AdvancedEncryption.ExpLUT.Practical.ColumnRetry
