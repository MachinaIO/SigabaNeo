import PE.ExpLUT.Practical.Reliability.JointTV
import PE.ExpLUT.Practical.MarginalChecks

/-! One-key joint statistical guarantees, including aborts, for all eight concrete cores. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness SpectralSampler ConcreteSpectral AnchorTail

def shortJoint : ℝ := 396/10^13
def longJoint : ℝ := 295/10^7

local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩

theorem small_fees : Fees smallProfile
    (generated smallProfile factors smallInitialized) 340 shortFee (12011/10^15) shortJoint := by
  refine ⟨rfl,by decide,small_within,?_,small_admission,
    by norm_num,by norm_num [shortFee],?_⟩
  · intro T h a u
    exact (small_columns T h a u).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  · rw [show small.W = 4 from rfl]
    norm_num [multiplier,shortFee,shortJoint]

theorem small_compared :
    Compared small_fits smallPE smallProfile (extensionDraw small factors).law none shortJoint ∧
    Compared small_fits ColumnRetry.small23 smallProfile
      (extLaw small Extension.short 4) (some 23) shortJoint :=
  ⟨small_fees.original small_fits,
   small_fees.retried small_fits Extension.short 23⟩

local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩

theorem noisy_fees : Fees noisyProfile
    (generated noisyProfile factors noisyInitialized) 340 shortFee (12011/10^15) shortJoint := by
  refine ⟨rfl,by decide,noisy_within,?_,noisy_admission,
    by norm_num,by norm_num [shortFee],?_⟩
  · intro T h a u
    exact (noisy_columns T h a u).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  · rw [show smallNoisy.W = 4 from rfl]
    norm_num [multiplier,shortFee,shortJoint]

theorem noisy_compared :
    Compared noisy_fits noisyPE noisyProfile (extensionDraw smallNoisy factors).law none shortJoint ∧
    Compared noisy_fits ColumnRetry.noisy23 noisyProfile
      (extLaw smallNoisy Extension.short 4) (some 23) shortJoint :=
  ⟨noisy_fees.original noisy_fits,
   noisy_fees.retried noisy_fits Extension.short 23⟩

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem calendar_fees : Fees calendarProfile
    (generated calendarProfile factors calendarInitialized) 21000 longFee (43906/10^19) longJoint := by
  refine ⟨rfl,by decide,calendar_within,calendar_columns,calendar_admission,
    by norm_num,by norm_num [longFee],?_⟩
  · rw [show calendar.W = 256 from rfl]
    norm_num [multiplier,longFee,longJoint]

theorem calendar_compared :
    Compared calendar_fits calendarPE calendarProfile (extensionDraw calendar factors).law none longJoint ∧
    Compared calendar_fits Extension.calendarFivePE calendarProfile
      (extLaw calendar Extension.long 4) none longJoint ∧
    Compared calendar_fits ColumnRetry.calendar23 calendarProfile
      (extLaw calendar Extension.long 4) (some 23) longJoint ∧
    Compared calendar_fits ColumnRetry.calendar64 calendarProfile
      (extLaw calendar Extension.long 4) (some 64) longJoint := by
  rw [calendarPE,core_as_original,Extension.calendarFivePE,core_as_indexed,
    ColumnRetry.calendar23,core_as_retried,ColumnRetry.calendar64,core_as_retried]
  exact ⟨calendar_fees.original calendar_fits,calendar_fees.indexed calendar_fits Extension.long 4,
   calendar_fees.retried calendar_fits Extension.long 23,
   calendar_fees.retried calendar_fits Extension.long 64⟩

#print axioms small_compared
#print axioms noisy_compared
#print axioms calendar_compared
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
