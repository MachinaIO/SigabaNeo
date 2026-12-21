import PE.ExpLUT.Practical.FastWords.Safety

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
open Source BlockSampler Cslib SigabaNeo.Encode SigabaNeo.Tape.Reject FiniteSampler

def loadedTables (g : Geometry P) :=
  generated P weightWords (by rw [weights_loaded.2];exact g.initialized)

theorem loaded_tables (g : Geometry P) : loadedTables g = generated P factors g.initialized := by
  unfold loadedTables
  generalize_proofs h
  revert h
  rw [weights_loaded.2]
  intro _
  rfl

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_checked_words (I : Input small) (ha : Admitted smallProfile I.T 340) :
    FullCheck 3 smallBytes I smallProfile :=
  full (small_config I ha) small_geometry

theorem small_centers (I : Input small) (ha : Admitted smallProfile I.T 340) :
    flatCenters 3 smallBytes I smallProfile = rawCenters 3 I smallProfile :=
  (small_checked_words I ha).equality

theorem small_sampleG (v : Compact.R small) (i : Tower small) (r : Fin small.n)
    (D : Draws small) (h : Start D i r) :
    SampleG small_geometry smallBytes v i r ⟨0,by decide⟩ [⟨2,by decide⟩,⟨1,by decide⟩] D :=
  three_digits small_loaded h rfl rfl rfl rfl

theorem small_packed_column (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (flatColumn 3 smallBytes I smallProfile (loadedTables small_geometry)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  rw [flat_column (small_checked_words I ha),loaded_tables]
  exact small_integer_column I ha

theorem small_target (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (flatColumn 3 smallBytes I smallProfile (loadedTables small_geometry)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (1/2^35)) :=
  (small_packed_column I ha).mono (ENNReal.ofReal_le_ofReal (by norm_num))

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_checked_words (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    FullCheck 3 smallBytes I noisyProfile :=
  full (noisy_config I ha) noisy_geometry

theorem noisy_centers (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    flatCenters 3 smallBytes I noisyProfile = rawCenters 3 I noisyProfile :=
  (noisy_checked_words I ha).equality

theorem noisy_sampleG (v : Compact.R smallNoisy) (i : Tower smallNoisy) (r : Fin smallNoisy.n)
    (D : Draws smallNoisy) (h : Start D i r) :
    SampleG noisy_geometry smallBytes v i r ⟨0,by decide⟩ [⟨2,by decide⟩,⟨1,by decide⟩] D :=
  three_digits noisy_loaded h rfl rfl rfl rfl

theorem noisy_packed_column (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (flatColumn 3 smallBytes I noisyProfile (loadedTables noisy_geometry)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  rw [flat_column (noisy_checked_words I ha),loaded_tables]
  exact noisy_integer_column I ha

theorem noisy_target (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (flatColumn 3 smallBytes I noisyProfile (loadedTables noisy_geometry)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (1/2^35)) :=
  (noisy_packed_column I ha).mono (ENNReal.ofReal_le_ofReal (by norm_num))

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_checked_words (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    FullCheck 14 calendarBytes I calendarProfile :=
  full (calendar_config I ha) calendar_geometry

theorem calendar_centers (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    flatCenters 14 calendarBytes I calendarProfile = rawCenters 14 I calendarProfile :=
  (calendar_checked_words I ha).equality

theorem calendar_sampleG (v : Compact.R calendar) (i : Tower calendar) (r : Fin calendar.n)
    (D : Draws calendar) (h : Start D i r) :
    SampleG calendar_geometry calendarBytes v i r ⟨0,by decide⟩ [⟨1,by decide⟩] D := by
  have hp : ∀ q ∈ calendar.qPrimes, q < 2^24 := by decide +kernel
  exact two_digits calendar_loaded h rfl rfl rfl (hp _ (List.get_mem _ _))

theorem calendar_packed_column (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (flatColumn 14 calendarBytes I calendarProfile (loadedTables calendar_geometry)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (117/10^9)) := by
  rw [flat_column (calendar_checked_words I ha),loaded_tables]
  exact calendar_integer_column I ha

theorem calendar_target (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (flatColumn 14 calendarBytes I calendarProfile (loadedTables calendar_geometry)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (1/2^23)) :=
  (calendar_packed_column I ha).mono (ENNReal.ofReal_le_ofReal (by norm_num))

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
