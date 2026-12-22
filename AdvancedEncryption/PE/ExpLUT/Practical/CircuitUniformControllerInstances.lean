import PE.ExpLUT.Practical.CircuitUniformControllerLaw
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job describe encWork Work)
open Virtual (staged data Certified Charges)
open Portable (RationalCompiler)
variable {p : Params} {P : Profile p} {d k t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)
variable {S : Type} [Finite S] {tapes c e u v : ℕ} {tm : MultiTapeTM tapes Bool S}
  (w : RationalCompiler tm c e u v)

theorem short_retry (r : ℕ) : Admits 0 (.retry Extension.short r) := ⟨by simp only [Schedule.indexedParams]; decide,by simp only [Schedule.indexedParams]; decide⟩
theorem long_retry (r : ℕ) : Admits 0 (.retry Extension.long r) := ⟨by simp only [Schedule.indexedParams]; decide,by simp only [Schedule.indexedParams]; decide⟩
theorem long_index (r : ℕ) : Admits 0 (.indexed Extension.long r) := ⟨by simp only [Schedule.indexedParams]; decide,by simp only [Schedule.indexedParams]; decide⟩

include w

theorem smallPE_controller (j : StageId) :
    Result (staged tm c e (board small_fits smallInitialized small_ok 0))
      (message small 3 small.tMax classical j)
      (answer small_fits smallInitialized small_ok 0 small.tMax classical j) (select smallPE j) :=
  original small_fits smallInitialized small_ok w j

theorem noisyPE_controller (j : StageId) :
    Result (staged tm c e (board noisy_fits noisyInitialized noisy_ok 0))
      (message smallNoisy 3 smallNoisy.tMax classical j)
      (answer noisy_fits noisyInitialized noisy_ok 0 smallNoisy.tMax classical j) (select noisyPE j) :=
  original noisy_fits noisyInitialized noisy_ok w j

theorem calendarPE_controller (j : StageId) :
    Result (staged tm c e (board calendar_fits calendarInitialized calendar_ok 0))
      (message calendar 14 calendar.tMax classical j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax classical j) (select calendarPE j) :=
  original calendar_fits calendarInitialized calendar_ok w j

theorem calendarFivePE_controller (j : StageId) :
    Result (staged tm c e (board calendar_fits calendarInitialized calendar_ok 0))
      (message calendar 14 calendar.tMax (.indexed Extension.long 4) j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax (.indexed Extension.long 4) j) (select Extension.calendarFivePE j) :=
  build_stage calendar_fits calendarInitialized calendar_ok w (long_index 4) j

theorem small23_controller (j : StageId) :
    Result (staged tm c e (board small_fits smallInitialized small_ok 0))
      (message small 3 small.tMax (.retry Extension.short 23) j)
      (answer small_fits smallInitialized small_ok 0 small.tMax (.retry Extension.short 23) j) (select ColumnRetry.small23 j) :=
  build_stage small_fits smallInitialized small_ok w (short_retry 23) j

theorem noisy23_controller (j : StageId) :
    Result (staged tm c e (board noisy_fits noisyInitialized noisy_ok 0))
      (message smallNoisy 3 smallNoisy.tMax (.retry Extension.short 23) j)
      (answer noisy_fits noisyInitialized noisy_ok 0 smallNoisy.tMax (.retry Extension.short 23) j) (select ColumnRetry.noisy23 j) :=
  build_stage noisy_fits noisyInitialized noisy_ok w (short_retry 23) j

theorem calendar23_controller (j : StageId) :
    Result (staged tm c e (board calendar_fits calendarInitialized calendar_ok 0))
      (message calendar 14 calendar.tMax (.retry Extension.long 23) j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax (.retry Extension.long 23) j) (select ColumnRetry.calendar23 j) :=
  build_stage calendar_fits calendarInitialized calendar_ok w (long_retry 23) j

theorem calendar64_controller (j : StageId) :
    Result (staged tm c e (board calendar_fits calendarInitialized calendar_ok 0))
      (message calendar 14 calendar.tMax (.retry Extension.long 64) j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax (.retry Extension.long 64) j) (select ColumnRetry.calendar64 j) :=
  build_stage calendar_fits calendarInitialized calendar_ok w (long_retry 64) j

end Tables
end ExpLUTSaved.Uniform
