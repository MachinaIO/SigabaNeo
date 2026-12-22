import PE.ExpLUT.Practical.Source.Sharp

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

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

open BlockSampler
set_option maxRecDepth 6000

theorem width_ok : 20.9 ≤ variance trapdoorStdDev := by norm_num [variance,trapdoorStdDev]

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_sharp_conditions (I : Input small) (ha : Admitted smallProfile I.T 340) :
    Sharp I smallProfile smallSharp 227700 :=
  small_power I _ rfl rfl rfl rfl rfl rfl rfl small_table_bound ha small_surrogate

theorem small_sharp_stability (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (untruncated (scheme I smallProfile)) (Convolution.reference smallProfile.gadgetStd I.T)
      (ENNReal.ofReal (cost smallSharp (25/10^13))) :=
  scaled_sharp I _ small_sizes (small_sharp_conditions I ha) width_ok small_budget

theorem small_sharp_finite (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (columnCost small (cost smallSharp (25/10^13)))) :=
  column_with_fee (fee := (cost smallSharp (25/10^13))) (by norm_num [cost,smallSharp])
    I _ small_sizes (small_sharp_conditions I ha).2.1 (small_sharp_stability I ha)
    rfl small_gpv_width (by decide +kernel) small_surrogate _ (small_trials I)

theorem small_sharp_tv (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (231/10^13)) := by
  apply (small_sharp_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, cost, ε, smallSharp, Params.mB, small])

theorem noisy_budget : Budget smallNoisy smallSharp (25/10^13) := by
  constructor <;> norm_num [smallSharp, smooth, meanLoss, Coordinate, Params.mB, smallNoisy,small]

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_sharp_conditions (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    Sharp I noisyProfile smallSharp 227700 :=
  small_power I _ rfl rfl rfl rfl rfl rfl rfl noisy_table_bound ha noisy_surrogate

theorem noisy_sharp_stability (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (untruncated (scheme I noisyProfile)) (Convolution.reference noisyProfile.gadgetStd I.T)
      (ENNReal.ofReal (cost smallSharp (25/10^13))) :=
  scaled_sharp I _ noisy_sizes (noisy_sharp_conditions I ha) width_ok noisy_budget

theorem noisy_sharp_finite (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (columnCost smallNoisy (cost smallSharp (25/10^13)))) :=
  column_with_fee (fee := (cost smallSharp (25/10^13))) (by norm_num [cost,smallSharp])
    I _ noisy_sizes (noisy_sharp_conditions I ha).2.1 (noisy_sharp_stability I ha)
    rfl noisy_gpv_width (by decide +kernel) noisy_surrogate _ (noisy_trials I)

theorem noisy_sharp_tv (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (231/10^13)) := by
  apply (noisy_sharp_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, cost, ε, smallSharp, Params.mB, smallNoisy, small])

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_sharp_conditions (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    Sharp I calendarProfile calendarSharp 78050000 :=
  calendar_power I _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound ha calendar_surrogate

theorem calendar_sharp_stability (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (cost calendarSharp (1945/10^8))) :=
  scaled_sharp I _ calendar_sizes (calendar_sharp_conditions I ha) width_ok calendar_budget

theorem calendar_sharp_finite (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (columnCost calendar (cost calendarSharp (1945/10^8)))) :=
  column_with_fee (fee := (cost calendarSharp (1945/10^8))) (by norm_num [cost,calendarSharp])
    I _ calendar_sizes (calendar_sharp_conditions I ha).2.1 (calendar_sharp_stability I ha)
    rfl calendar_gpv_width (by decide +kernel) calendar_surrogate _ (calendar_trials I)

theorem calendar_sharp_tv (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (2143/10^8)) := by
  apply (calendar_sharp_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, cost, ε, calendarSharp, Params.mB, calendar])

end
end AdvancedEncryption.ExpLUT.Practical.Source
