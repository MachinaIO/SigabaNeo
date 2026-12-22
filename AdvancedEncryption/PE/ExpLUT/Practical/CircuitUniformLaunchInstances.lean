import PE.ExpLUT.Practical.CircuitUniformLaunchCost
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open RationalTape.Auto (Driver)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)
  (D : Driver)

theorem smallPE_automatic (j : StageId) :
    Result (maker small_fits smallInitialized small_ok D classical)
      (tape small 3 small.tMax classical j)
      (code small_fits smallInitialized small_ok small.tMax classical j)
      (select smallPE j) :=
  auto_original small_fits smallInitialized small_ok D j

theorem noisyPE_automatic (j : StageId) :
    Result (maker noisy_fits noisyInitialized noisy_ok D classical)
      (tape smallNoisy 3 smallNoisy.tMax classical j)
      (code noisy_fits noisyInitialized noisy_ok smallNoisy.tMax classical j)
      (select noisyPE j) :=
  auto_original noisy_fits noisyInitialized noisy_ok D j

theorem calendarPE_automatic (j : StageId) :
    Result (maker calendar_fits calendarInitialized calendar_ok D classical)
      (tape calendar 14 calendar.tMax classical j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax classical j)
      (select calendarPE j) :=
  auto_original calendar_fits calendarInitialized calendar_ok D j

theorem calendarFivePE_automatic (j : StageId) :
    Result (maker calendar_fits calendarInitialized calendar_ok D (.indexed Extension.long 4))
      (tape calendar 14 calendar.tMax (.indexed Extension.long 4) j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax (.indexed Extension.long 4) j)
      (select Extension.calendarFivePE j) :=
  auto_stage calendar_fits calendarInitialized calendar_ok D (.indexed Extension.long 4) j

theorem small23_automatic (j : StageId) :
    Result (maker small_fits smallInitialized small_ok D (.retry Extension.short 23))
      (tape small 3 small.tMax (.retry Extension.short 23) j)
      (code small_fits smallInitialized small_ok small.tMax (.retry Extension.short 23) j)
      (select ColumnRetry.small23 j) :=
  auto_stage small_fits smallInitialized small_ok D (.retry Extension.short 23) j

theorem noisy23_automatic (j : StageId) :
    Result (maker noisy_fits noisyInitialized noisy_ok D (.retry Extension.short 23))
      (tape smallNoisy 3 smallNoisy.tMax (.retry Extension.short 23) j)
      (code noisy_fits noisyInitialized noisy_ok smallNoisy.tMax (.retry Extension.short 23) j)
      (select ColumnRetry.noisy23 j) :=
  auto_stage noisy_fits noisyInitialized noisy_ok D (.retry Extension.short 23) j

theorem calendar23_automatic (j : StageId) :
    Result (maker calendar_fits calendarInitialized calendar_ok D (.retry Extension.long 23))
      (tape calendar 14 calendar.tMax (.retry Extension.long 23) j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax (.retry Extension.long 23) j)
      (select ColumnRetry.calendar23 j) :=
  auto_stage calendar_fits calendarInitialized calendar_ok D (.retry Extension.long 23) j

theorem calendar64_automatic (j : StageId) :
    Result (maker calendar_fits calendarInitialized calendar_ok D (.retry Extension.long 64))
      (tape calendar 14 calendar.tMax (.retry Extension.long 64) j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax (.retry Extension.long 64) j)
      (select ColumnRetry.calendar64 j) :=
  auto_stage calendar_fits calendarInitialized calendar_ok D (.retry Extension.long 64) j

end Tables
end ExpLUTSaved.Uniform
