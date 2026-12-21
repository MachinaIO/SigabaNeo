import PE.ExpLUT.Practical.Source.Numbers

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

open BlockSampler
set_option maxRecDepth 6000

theorem stability [NeZero p.q] (I : Input p) (P : Profile p)
    {N M : ℕ} {u : Accuracy} {s : ℝ} (sz : Sizes P M) (hs : Surrogate P)
    (h : Config P s u N) (ha : Allowed I.T s) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge p u)) := by
  obtain ⟨_,hc,he⟩ := conditions h ha hs.whiteGrid hs.seed
  exact scaled_tight I P sz (op_bound h.room.pos ha) h.room _ hc he

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_verified : Config smallProfile 340 smallFee 258500 :=
  small_config _ rfl rfl rfl rfl rfl rfl rfl small_table_bound

theorem small_conditions (I : Input small) (ha : Allowed I.T 340) :
    Domain I smallProfile ∧ ErrorBound smallFee I smallProfile (perUnit (matrix I smallProfile)) ∧
    Residual smallFee I smallProfile (matrix I smallProfile) 258500 :=
  conditions small_verified ha rfl rfl

theorem small_stable (I : Input small) (ha : Allowed I.T 340) :
    CloseTo (untruncated (scheme I smallProfile)) (Convolution.reference smallProfile.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge small smallFee)) :=
  stability I _ small_sizes small_surrogate small_verified ha

theorem small_finite (I : Input small) (ha : Allowed I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (tightColumn small smallFee)) :=
  column_tight I _ small_sizes (small_conditions I ha).1 (small_stable I ha)
    rfl small_gpv_width (by decide +kernel) small_surrogate _ (small_trials I)

theorem small_tv (I : Input small) (ha : Allowed I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (58/10^11)) := by
  apply (small_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [tightColumn, calls, tightCharge, ε, smallFee, Params.mB, small])

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_verified : Config noisyProfile 340 smallFee 258500 :=
  small_config _ rfl rfl rfl rfl rfl rfl rfl noisy_table_bound

theorem noisy_conditions (I : Input smallNoisy) (ha : Allowed I.T 340) :
    Domain I noisyProfile ∧ ErrorBound smallFee I noisyProfile (perUnit (matrix I noisyProfile)) ∧
    Residual smallFee I noisyProfile (matrix I noisyProfile) 258500 :=
  conditions noisy_verified ha rfl rfl

theorem noisy_stable (I : Input smallNoisy) (ha : Allowed I.T 340) :
    CloseTo (untruncated (scheme I noisyProfile)) (Convolution.reference noisyProfile.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge smallNoisy smallFee)) :=
  stability I _ noisy_sizes noisy_surrogate noisy_verified ha

theorem noisy_finite (I : Input smallNoisy) (ha : Allowed I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (tightColumn smallNoisy smallFee)) :=
  column_tight I _ noisy_sizes (noisy_conditions I ha).1 (noisy_stable I ha)
    rfl noisy_gpv_width (by decide +kernel) noisy_surrogate _ (noisy_trials I)

theorem noisy_tv (I : Input smallNoisy) (ha : Allowed I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (58/10^11)) := by
  apply (noisy_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [tightColumn, calls, tightCharge, ε, smallFee, Params.mB, smallNoisy, small])

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_verified : Config calendarProfile 21000 calendarFee 78150000 :=
  calendar_config _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound

theorem calendar_conditions (I : Input calendar) (ha : Allowed I.T 21000) :
    Domain I calendarProfile ∧ ErrorBound calendarFee I calendarProfile (perUnit (matrix I calendarProfile)) ∧
    Residual calendarFee I calendarProfile (matrix I calendarProfile) 78150000 :=
  conditions calendar_verified ha rfl rfl

theorem calendar_stable (I : Input calendar) (ha : Allowed I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge calendar calendarFee)) :=
  stability I _ calendar_sizes calendar_surrogate calendar_verified ha

theorem calendar_finite (I : Input calendar) (ha : Allowed I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (tightColumn calendar calendarFee)) :=
  column_tight I _ calendar_sizes (calendar_conditions I ha).1 (calendar_stable I ha)
    rfl calendar_gpv_width (by decide +kernel) calendar_surrogate _ (calendar_trials I)

theorem calendar_tv (I : Input calendar) (ha : Allowed I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (602/10000)) := by
  apply (calendar_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [tightColumn, calls, tightCharge, ε, calendarFee, Params.mB, calendar])

end
end AdvancedEncryption.ExpLUT.Practical.Source
