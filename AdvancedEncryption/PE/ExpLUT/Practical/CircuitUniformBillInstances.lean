import PE.ExpLUT.Practical.CircuitUniformBillTables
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

theorem smallPE_register (j : StageId) :
    Result (fun _ => engine small_fits smallInitialized small_ok small.tMax classical j)
      (registers smallInitialized small_ok classical j)
      (code small_fits smallInitialized small_ok small.tMax classical j)
      (select smallPE j) :=
  classical_stage small_fits smallInitialized small_ok j

theorem noisyPE_register (j : StageId) :
    Result (fun _ => engine noisy_fits noisyInitialized noisy_ok smallNoisy.tMax classical j)
      (registers noisyInitialized noisy_ok classical j)
      (code noisy_fits noisyInitialized noisy_ok smallNoisy.tMax classical j)
      (select noisyPE j) :=
  classical_stage noisy_fits noisyInitialized noisy_ok j

theorem calendarPE_register (j : StageId) :
    Result (fun _ => engine calendar_fits calendarInitialized calendar_ok calendar.tMax classical j)
      (registers calendarInitialized calendar_ok classical j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax classical j)
      (select calendarPE j) :=
  classical_stage calendar_fits calendarInitialized calendar_ok j

theorem calendarFivePE_register (j : StageId) :
    Result (fun _ => engine calendar_fits calendarInitialized calendar_ok calendar.tMax (.indexed Extension.long 4) j)
      (registers calendarInitialized calendar_ok (.indexed Extension.long 4) j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax (.indexed Extension.long 4) j)
      (select Extension.calendarFivePE j) :=
  register_stage calendar_fits calendarInitialized calendar_ok (.indexed Extension.long 4) j

theorem small23_register (j : StageId) :
    Result (fun _ => engine small_fits smallInitialized small_ok small.tMax (.retry Extension.short 23) j)
      (registers smallInitialized small_ok (.retry Extension.short 23) j)
      (code small_fits smallInitialized small_ok small.tMax (.retry Extension.short 23) j)
      (select ColumnRetry.small23 j) :=
  register_stage small_fits smallInitialized small_ok (.retry Extension.short 23) j

theorem noisy23_register (j : StageId) :
    Result (fun _ => engine noisy_fits noisyInitialized noisy_ok smallNoisy.tMax (.retry Extension.short 23) j)
      (registers noisyInitialized noisy_ok (.retry Extension.short 23) j)
      (code noisy_fits noisyInitialized noisy_ok smallNoisy.tMax (.retry Extension.short 23) j)
      (select ColumnRetry.noisy23 j) :=
  register_stage noisy_fits noisyInitialized noisy_ok (.retry Extension.short 23) j

theorem calendar23_register (j : StageId) :
    Result (fun _ => engine calendar_fits calendarInitialized calendar_ok calendar.tMax (.retry Extension.long 23) j)
      (registers calendarInitialized calendar_ok (.retry Extension.long 23) j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax (.retry Extension.long 23) j)
      (select ColumnRetry.calendar23 j) :=
  register_stage calendar_fits calendarInitialized calendar_ok (.retry Extension.long 23) j

theorem calendar64_register (j : StageId) :
    Result (fun _ => engine calendar_fits calendarInitialized calendar_ok calendar.tMax (.retry Extension.long 64) j)
      (registers calendarInitialized calendar_ok (.retry Extension.long 64) j)
      (code calendar_fits calendarInitialized calendar_ok calendar.tMax (.retry Extension.long 64) j)
      (select ColumnRetry.calendar64 j) :=
  register_stage calendar_fits calendarInitialized calendar_ok (.retry Extension.long 64) j

end Tables
end ExpLUTSaved.Uniform
