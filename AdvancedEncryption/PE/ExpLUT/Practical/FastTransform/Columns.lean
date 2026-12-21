import PE.ExpLUT.Practical.FastTransform.AxisStability

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
open BlockSampler

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_complete (I : Input small) (ha : Admitted smallProfile I.T 340) :
    Complete 3 I smallProfile smallAcc 227700 ∧ Ranges 3 I smallProfile :=
  small_estimates I _ rfl rfl rfl rfl rfl rfl rfl small_table_bound small_plan ha small_surrogate

theorem small_fast_column (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (columnQ 3 I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  have hh := (small_complete I ha).1
  have h := fast_stability 3 I _ small_sizes hh small_trace width_ok
  apply (column_transfer 3 (by norm_num [avgCost,smallAcc]) I _ small_sizes hh.2.1 h
    rfl small_gpv_width (by decide +kernel) small_surrogate _
    (Strict.draw_bounds I _ smallInitialized small_surrogate small_gaussians small_checks)).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [Strict.columnCost,calls,avgCost,ε,Params.mB,small,smallAcc])

theorem noisy_trace : Strict.TraceBudget smallNoisy smallAcc 227700 400 (9/10^13) := by
  constructor <;> norm_num [smallAcc,variance,Coordinate,smallNoisy,small,Params.mB,smooth,Strict.traceLoss]

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_complete (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    Complete 3 I noisyProfile smallAcc 227700 ∧ Ranges 3 I noisyProfile :=
  small_estimates I _ rfl rfl rfl rfl rfl rfl rfl noisy_table_bound noisy_plan ha noisy_surrogate

theorem noisy_fast_column (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (columnQ 3 I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  have hh := (noisy_complete I ha).1
  have h := fast_stability 3 I _ noisy_sizes hh noisy_trace width_ok
  apply (column_transfer 3 (by norm_num [avgCost,smallAcc]) I _ noisy_sizes hh.2.1 h
    rfl noisy_gpv_width (by decide +kernel) noisy_surrogate _
    (Strict.draw_bounds I _ noisyInitialized noisy_surrogate noisy_gaussians noisy_checks)).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [Strict.columnCost,calls,avgCost,ε,Params.mB,smallNoisy,smallAcc,small])

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_complete (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    Complete 14 I calendarProfile calendarAcc 78050000 ∧ Ranges 14 I calendarProfile ∧
    Frobenius (fastCov I calendarProfile) (target I calendarProfile) 78050000 (30/10^15) :=
  calendar_estimates I _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound calendar_plan ha calendar_surrogate

theorem calendar_fast_column (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (columnQ 14 I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (117/10^9)) := by
  have hh := (calendar_complete I ha).1
  have h := axis_stability (C := 62/10^9) I _ calendar_sizes hh (calendar_complete I ha).2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [smooth,axisLoss]) width_ok
  apply (column_transfer 14 (by norm_num [avgCost,calendarAcc]) I _ calendar_sizes hh.2.1 h
    rfl calendar_gpv_width (by decide +kernel) calendar_surrogate _
    (Strict.draw_bounds I _ calendarInitialized calendar_surrogate calendar_gaussians calendar_checks)).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [Strict.columnCost,calls,avgCost,ε,Params.mB,calendar,calendarAcc])

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
