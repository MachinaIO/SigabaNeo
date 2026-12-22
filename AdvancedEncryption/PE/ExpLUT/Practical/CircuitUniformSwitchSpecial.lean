import PE.ExpLUT.Practical.CircuitUniformSwitchShared

/-! All eight named profiles use the same public 64-bit schedule layout.
For example a single calendar transition table covers the four named
calendar configurations and all four stages for every depth and attempt count up to
the selected capacity. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Tables
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

variable {n : ℕ}
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open Switch (Builder Front)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

theorem longIndex : Admits 0 (.indexed Extension.long 4) := ⟨by decide,by decide⟩
theorem shortRow (r : ℕ) : Admits 0 (.retry Extension.short r) :=
  ⟨by simp only [Schedule.indexedParams]; decide,by simp only [Schedule.indexedParams]; decide⟩
theorem longRow (r : ℕ) : Admits 0 (.retry Extension.long r) :=
  ⟨by simp only [Schedule.indexedParams]; decide,by simp only [Schedule.indexedParams]; decide⟩

theorem smallPE_shared (l : small.tMax ≤ n) (j : StageId) :
    Result (fun _ => shared small_fits smallInitialized small_ok 0 n)
      (header smallInitialized small_ok baseline small.tMax j)
      (answer small_fits smallInitialized small_ok 0 small.tMax classical j)
      (select smallPE j) :=
  shared_classical small_fits smallInitialized small_ok l j

theorem noisyPE_shared (l : smallNoisy.tMax ≤ n) (j : StageId) :
    Result (fun _ => shared noisy_fits noisyInitialized noisy_ok 0 n)
      (header noisyInitialized noisy_ok baseline smallNoisy.tMax j)
      (answer noisy_fits noisyInitialized noisy_ok 0 smallNoisy.tMax classical j)
      (select noisyPE j) :=
  shared_classical noisy_fits noisyInitialized noisy_ok l j

theorem calendarPE_shared (l : calendar.tMax ≤ n) (j : StageId) :
    Result (fun _ => shared calendar_fits calendarInitialized calendar_ok 0 n)
      (header calendarInitialized calendar_ok baseline calendar.tMax j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax classical j)
      (select calendarPE j) :=
  shared_classical calendar_fits calendarInitialized calendar_ok l j

theorem calendarFivePE_shared (l : calendar.tMax ≤ n) (r : 4 ≤ n) (j : StageId) :
    Result (fun _ => shared calendar_fits calendarInitialized calendar_ok 0 n)
      (header calendarInitialized calendar_ok longIndex calendar.tMax j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax (.indexed Extension.long 4) j)
      (select Extension.calendarFivePE j) :=
  shared_stage calendar_fits calendarInitialized calendar_ok (.indexed Extension.long 4) longIndex l r j

theorem small23_shared (l : small.tMax ≤ n) (r : 23 ≤ n) (j : StageId) :
    Result (fun _ => shared small_fits smallInitialized small_ok 0 n)
      (header smallInitialized small_ok (shortRow 23) small.tMax j)
      (answer small_fits smallInitialized small_ok 0 small.tMax (.retry Extension.short 23) j)
      (select ColumnRetry.small23 j) :=
  shared_stage small_fits smallInitialized small_ok (.retry Extension.short 23) (shortRow 23) l r j

theorem noisy23_shared (l : smallNoisy.tMax ≤ n) (r : 23 ≤ n) (j : StageId) :
    Result (fun _ => shared noisy_fits noisyInitialized noisy_ok 0 n)
      (header noisyInitialized noisy_ok (shortRow 23) smallNoisy.tMax j)
      (answer noisy_fits noisyInitialized noisy_ok 0 smallNoisy.tMax (.retry Extension.short 23) j)
      (select ColumnRetry.noisy23 j) :=
  shared_stage noisy_fits noisyInitialized noisy_ok (.retry Extension.short 23) (shortRow 23) l r j

theorem calendar23_shared (l : calendar.tMax ≤ n) (r : 23 ≤ n) (j : StageId) :
    Result (fun _ => shared calendar_fits calendarInitialized calendar_ok 0 n)
      (header calendarInitialized calendar_ok (longRow 23) calendar.tMax j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax (.retry Extension.long 23) j)
      (select ColumnRetry.calendar23 j) :=
  shared_stage calendar_fits calendarInitialized calendar_ok (.retry Extension.long 23) (longRow 23) l r j

theorem calendar64_shared (l : calendar.tMax ≤ n) (r : 64 ≤ n) (j : StageId) :
    Result (fun _ => shared calendar_fits calendarInitialized calendar_ok 0 n)
      (header calendarInitialized calendar_ok (longRow 64) calendar.tMax j)
      (answer calendar_fits calendarInitialized calendar_ok 0 calendar.tMax (.retry Extension.long 64) j)
      (select ColumnRetry.calendar64 j) :=
  shared_stage calendar_fits calendarInitialized calendar_ok (.retry Extension.long 64) (longRow 64) l r j

end ExpLUTSaved.Uniform.Tables
