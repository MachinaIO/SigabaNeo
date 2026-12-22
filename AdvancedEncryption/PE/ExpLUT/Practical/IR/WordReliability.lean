import PE.ExpLUT.Practical.IR.WordRelease
import PE.ExpLUT.Practical.Reliability.Restart

/-! Unconditional mass of abort and the independent prepublication restart guarantee for guarded word sampling. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open SpectralSampler Correctness
open Reliability.CalendarTape
variable {P : Profile p} (H : FinitePE.Fits p) (z : Initialized P factors) (m : Template)
  (q : Settings P) (h : Eval.Two p) (init : ℕ → Buffer)

open Cslib.Probability SigabaNeo SigabaNeo.Tape.Reject
open Reliability AnchorTail ConcreteSpectral
local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩
local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩
local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem small_bound (r : ℕ) (hr : 23 ≤ r) (F : FinitePE.BP small) (x : Attr small)
    (b : Bool) (auth : F.result x = 0) :
    failed small_fits F x b (compactWords (.retry Extension.short r) init) ≤ ENNReal.ofReal (1202/10^14) := by
  have k (K : PK small) (T : Trap small) (ha : Source.Admitted smallProfile T 340) :
      keyRisk (body small_fits smallInitialized (.retry Extension.short r)) F K T ≤ Reliability.allowance :=
    retried_bound small_fits smallProfile (generated smallProfile factors smallInitialized)
      F K T Extension.small_matches (by decide) hr le_rfl (small_fees.reliable T ha)
  exact plus (limit small_fits smallInitialized (.retry Extension.short r) smallSettings Backend.smallTwo init
    small_certified F x b (s:=340) small_cover
    rfl (by decide) (.inl rfl) small_safe auth k (compact_budget small_setup small_enc))
    small_admission (by norm_num) (by norm_num) (by norm_num)

theorem small_restart (r : ℕ) (hr : 23 ≤ r) :
    Restart.Guarantee small_fits (compactWords (.retry Extension.short r) init) 4 :=
  Restart.amplify _ _ (small_release (.retry Extension.short r) init).correct _
    (installed small_fits smallInitialized (.retry Extension.short r) smallSettings Backend.smallTwo init small_certified)
    4 (1202/10^14) (by norm_num) (by norm_num) (small_bound init r hr)

theorem noisy_bound (r : ℕ) (hr : 23 ≤ r) (F : FinitePE.BP smallNoisy) (x : Attr smallNoisy)
    (b : Bool) (auth : F.result x = 0) :
    failed noisy_fits F x b (noisyWords (.retry Extension.short r) init) ≤ ENNReal.ofReal (126/10^13) := by
  have k (K : PK smallNoisy) (T : Trap smallNoisy) (ha : Source.Admitted noisyProfile T 340) :
      keyRisk (body noisy_fits noisyInitialized (.retry Extension.short r)) F K T ≤ Reliability.allowance :=
    retried_bound noisy_fits noisyProfile (generated noisyProfile factors noisyInitialized)
      F K T Extension.noisy_matches (by decide) hr le_rfl (noisy_fees.reliable T ha)
  exact plus (limit noisy_fits noisyInitialized (.retry Extension.short r) noisySettings Backend.noisyTwo init
    noisy_certified F x b (s:=340) noisy_cover
    rfl (by decide) (.inr rfl) noisy_safe auth k noisy_budget)
    noisy_admission (by norm_num) (by norm_num) (by norm_num)

theorem noisy_restart (r : ℕ) (hr : 23 ≤ r) :
    Restart.Guarantee noisy_fits (noisyWords (.retry Extension.short r) init) 4 :=
  Restart.amplify _ _ (noisy_release (.retry Extension.short r) init).correct _
    (installed noisy_fits noisyInitialized (.retry Extension.short r) noisySettings Backend.noisyTwo init noisy_certified)
    4 (126/10^13) (by norm_num) (by norm_num) (noisy_bound init r hr)

theorem calendar_bound (r : ℕ) (hr : 23 ≤ r) (F : FinitePE.BP calendar) (x : Attr calendar)
    (b : Bool) (auth : F.result x = 0) :
    failed calendar_fits F x b (calendarWords (.retry Extension.long r) init) ≤ ENNReal.ofReal (4391/10^18) := by
  have k (K : PK calendar) (T : Trap calendar) (ha : Source.Admitted calendarProfile T 21000) :
      keyRisk (body calendar_fits calendarInitialized (.retry Extension.long r)) F K T ≤ Reliability.allowance :=
    retried_bound calendar_fits calendarProfile (generated calendarProfile factors calendarInitialized)
      F K T Extension.calendar_matches (by decide) hr le_rfl (calendar_fees.reliable T ha)
  exact plus (limit calendar_fits calendarInitialized (.retry Extension.long r) calendarSettings Backend.calendarTwo init
    calendar_certified F x b (s:=21000) calendar_cover
    rfl (by decide) (.inr rfl) calendar_safe auth k (compact_budget calendar_setup calendar_enc))
    calendar_admission (by norm_num) (by norm_num) (by norm_num)

theorem calendar_restart (r : ℕ) (hr : 23 ≤ r) :
    Restart.Guarantee calendar_fits (calendarWords (.retry Extension.long r) init) 3 :=
  Restart.amplify _ _ (calendar_release (.retry Extension.long r) init).correct _
    (installed calendar_fits calendarInitialized (.retry Extension.long r) calendarSettings Backend.calendarTwo init calendar_certified)
    3 (4391/10^18) (by norm_num) (by norm_num) (calendar_bound init r hr)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
