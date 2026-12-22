import PE.ExpLUT.Practical.Reliability.FastRisk
import PE.ExpLUT.Practical.Reliability.Restart

/-! Unconditional failure bounds for the fast integer protocol and every retry budget of at least 23. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open SpectralSampler Correctness AnchorTail


namespace RadixTwo
local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩

def smallBody (r : ℕ) :=
  body 3 smallProfile (generated smallProfile factors smallInitialized) r small_fits Extension.short 4

def smallProtocol (r : ℕ) := protocol small_fits (smallBody r)

theorem small_verified (r : ℕ) : Verified small_fits (smallProtocol r) :=
  verify _ _ small_safe

theorem small_closed {r : ℕ} (hr : 23 ≤ r)
    (F : FinitePE.BP small) (x : Attr small) (b : Bool) (auth : F.result x = 0) :
    failed small_fits F x b (smallProtocol r) ≤ ENNReal.ofReal (1202/10^14) := by
  let D := generated smallProfile factors smallInitialized
  refine plus (total small_fits (smallBody r) F x b smallProfile 340 rfl (by decide) (.inl rfl)
    small_safe auth ?_ (compact_budget small_setup small_enc)) small_admission
    (by norm_num) (by norm_num) (by norm_num)
  exact fun K T h => retried_bound 3 small_fits smallProfile D F K T Extension.small_matches
    (by decide) hr (by norm_num : (1:ℝ)/290000 ≤ 1/72) (small_columns T h)

theorem small_restart {r : ℕ} (hr : 23 ≤ r) :
    Restart.Guarantee small_fits (smallProtocol r) 4 :=
  Restart.amplify _ _ (small_verified r) (smallBody r) rfl 4 (1202/10^14)
    (by norm_num) (by norm_num) (small_closed hr)

local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩

def noisyBody (r : ℕ) :=
  body 3 noisyProfile (generated noisyProfile factors noisyInitialized) r noisy_fits Extension.short 4

def noisyProtocol (r : ℕ) := protocol noisy_fits (noisyBody r)

theorem noisy_verified (r : ℕ) : Verified noisy_fits (noisyProtocol r) :=
  verify _ _ noisy_safe

theorem noisy_closed {r : ℕ} (hr : 23 ≤ r)
    (F : FinitePE.BP smallNoisy) (x : Attr smallNoisy) (b : Bool) (auth : F.result x = 0) :
    failed noisy_fits F x b (noisyProtocol r) ≤ ENNReal.ofReal (126/10^13) := by
  let D := generated noisyProfile factors noisyInitialized
  refine plus (total noisy_fits (noisyBody r) F x b noisyProfile 340 rfl (by decide) (.inr rfl)
    noisy_safe auth ?_ noisy_budget) noisy_admission
    (by norm_num) (by norm_num) (by norm_num)
  exact fun K T h => retried_bound 3 noisy_fits noisyProfile D F K T Extension.noisy_matches
    (by decide) hr (by norm_num : (1:ℝ)/290000 ≤ 1/72) (noisy_columns T h)

theorem noisy_restart {r : ℕ} (hr : 23 ≤ r) :
    Restart.Guarantee noisy_fits (noisyProtocol r) 4 :=
  Restart.amplify _ _ (noisy_verified r) (noisyBody r) rfl 4 (126/10^13)
    (by norm_num) (by norm_num) (noisy_closed hr)

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

def calendarBody (r : ℕ) :=
  body 14 calendarProfile (generated calendarProfile factors calendarInitialized) r calendar_fits Extension.long 4

def calendarProtocol (r : ℕ) := protocol calendar_fits (calendarBody r)

theorem calendar_verified (r : ℕ) : Verified calendar_fits (calendarProtocol r) :=
  verify _ _ calendar_safe

theorem calendar_closed {r : ℕ} (hr : 23 ≤ r)
    (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool) (auth : F.result x = 0) :
    failed calendar_fits F x b (calendarProtocol r) ≤ ENNReal.ofReal (4391/10^18) := by
  let D := generated calendarProfile factors calendarInitialized
  refine plus (total calendar_fits (calendarBody r) F x b calendarProfile 21000 rfl (by decide) (.inr rfl)
    calendar_safe auth ?_ (compact_budget calendar_setup calendar_enc)) calendar_admission
    (by norm_num) (by norm_num) (by norm_num)
  exact fun K T h => retried_bound 14 calendar_fits calendarProfile D F K T Extension.calendar_matches
    (by decide) hr le_rfl (calendar_columns T h)

theorem calendar_restart {r : ℕ} (hr : 23 ≤ r) :
    Restart.Guarantee calendar_fits (calendarProtocol r) 3 :=
  Restart.amplify _ _ (calendar_verified r) (calendarBody r) rfl 3 (4391/10^18)
    (by norm_num) (by norm_num) (calendar_closed hr)

theorem noisy_floor (r : ℕ) (F : FinitePE.BP smallNoisy) (x : Attr smallNoisy) (b : Bool)
    (auth : F.result x = 0) :
    ENNReal.ofReal (5885014697/10^22) ≤ failed noisy_fits F x b (noisyProtocol r) :=
  noisy_enc.1.trans (enc_floor noisy_fits (noisyBody r) F x b (.inr rfl) noisy_safe auth)

#print axioms small_restart
#print axioms noisy_restart
#print axioms calendar_restart
#print axioms noisy_floor

end RadixTwo
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
