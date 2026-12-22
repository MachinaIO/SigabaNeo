import PE.ExpLUT.Practical.FastTransform.Columns
import PE.ExpLUT.Practical.FastTransform.Packing
import PE.ExpLUT.Practical.FastTransform.Scale
import PE.ExpLUT.Practical.FastTransform.RoundTrip
import PE.ExpLUT.Practical.FastTransform.RootSafety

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

/-- The deterministic part of a generated column on the admitted domain.
All centers are the real limbs of the final integer inverse. -/
structure Checked (d : ℕ) (I : Input p) (P : Profile p) : Prop where
  scale : ScaleRange P
  ranges : Ranges d I P
  pivots : ∀ j k, 0 < (rawLDL d I P j).D k
  trapStorage : ∀ j k i, packedC (rawTrap d I.T j k i)
  lowerStorage : ∀ j i k, packedC (rawLower d I P j i k)
  centerStorage : ∀ x i, (rawCenters d I P x i).natAbs < 2^127
  centers : rawCenters d I P = centersQ d I P

theorem checked (hf : bits P = 64) (hg : P.grid = 48) (hs : ScaleRange P) (a : Ranges d I P) :
    Checked d I P :=
  ⟨hs,a,raw_pivot hf a,packed_slots a,packed_lower hf a,centers_range hf hg a,read_centers hf hg a⟩

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_checked (I : Input small) (ha : Admitted smallProfile I.T 340) :
    Checked 3 I smallProfile :=
  checked rfl rfl small_scale (small_complete I ha).2

theorem small_integer_column (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (rawColumn 3 I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  rw [raw_column rfl rfl (small_checked I ha).ranges]
  exact small_fast_column I ha

theorem small_column (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (rawColumn 3 I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (1/2^35)) :=
  (small_integer_column I ha).mono (ENNReal.ofReal_le_ofReal (by norm_num))

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_checked (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    Checked 3 I noisyProfile :=
  checked rfl rfl noisy_scale (noisy_complete I ha).2

theorem noisy_integer_column (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (rawColumn 3 I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  rw [raw_column rfl rfl (noisy_checked I ha).ranges]
  exact noisy_fast_column I ha

theorem noisy_column (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (rawColumn 3 I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (1/2^35)) :=
  (noisy_integer_column I ha).mono (ENNReal.ofReal_le_ofReal (by norm_num))

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_checked (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    Checked 14 I calendarProfile :=
  checked rfl rfl calendar_scale (calendar_complete I ha).2.1

theorem calendar_integer_column (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (rawColumn 14 I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (117/10^9)) := by
  rw [raw_column rfl rfl (calendar_checked I ha).ranges]
  exact calendar_fast_column I ha

theorem calendar_column (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (rawColumn 14 I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (1/2^23)) :=
  (calendar_integer_column I ha).mono (ENNReal.ofReal_le_ofReal (by norm_num))

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
