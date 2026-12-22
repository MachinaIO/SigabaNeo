import PE.ExpLUT.Practical.Reliability.CalendarSession

/-! All three calendar guarantees after charging a pre-draw admission rule to the Setup law once. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Call
open Correctness SpectralSampler AnchorTail RadixTwo
local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

/-- No loss on the proven input domain. Values of the policy outside
that domain can be charged once to Setup. -/
def Covers (g : Policy calendar) := ∀ T, admissible T → g T

variable {g : Policy calendar} (hg : Covers g) {r : ℕ}

theorem verified (g : Policy calendar) (r : ℕ) : Verified calendar_fits (machine g r) :=
  Correctness.verify _ _ calendar_safe

include hg in
theorem key_agrees (r : ℕ) (F : FinitePE.BP calendar) (K : PK calendar) (T : Trap calendar)
    (ha : admissible T) :
    rawLaw (body g r) F K T = rawLaw (calendarBody r) F K T := by
  simp only [rawLaw,body,restricted,allow (hg T ha)]

include hg in
theorem closed (hr : 23 ≤ r) (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (auth : F.result x = 0) :
    failed calendar_fits F x b (machine g r) ≤ ENNReal.ofReal (4391/10^18) := by
  let D := generated calendarProfile factors calendarInitialized
  refine plus (total calendar_fits (body g r) F x b calendarProfile 21000 rfl (by decide) (.inr rfl)
    calendar_safe auth ?_ (compact_budget calendar_setup calendar_enc)) calendar_admission
    (by norm_num) (by norm_num) (by norm_num)
  intro K T ha
  change rawLaw (body g r) F K T none ≤ _
  rw [key_agrees hg _ F K T ha]
  exact RadixTwo.retried_bound 14 calendar_fits calendarProfile D F K T Extension.calendar_matches
    (by decide) hr le_rfl (RadixTwo.calendar_columns T ha)

include hg in
theorem restart (hr : 23 ≤ r) :
    Restart.Guarantee calendar_fits (machine g r) 3 :=
  Restart.amplify _ _ (verified g r) (body g r) rfl 3 (4391/10^18)
    (by norm_num) (by norm_num) (closed hg hr)

include hg in
theorem compared (r : ℕ) :
    Compared calendar_fits (machine g r) calendarProfile
      (extLaw calendar Extension.long 4) (some r) (30374/10^9) := by
  let h := calendar_rates
  intro F x b
  refine (issuance calendar_fits (body g r) F x b calendarProfile 21000 _
    (calendar.W * ENNReal.ofReal (multiplier (117/10^9))) h.ht h.hn ?_).mono ?_
  · intro K T ha
    rw [key_agrees hg _ F K T ha,calendarBody,exact_law]
    exact all_columns T (fun left u => accept_tv h.e0 (h.within ⟨left,T,u⟩ ha)
      (h.reliable T ha left u) r) _ F K
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact plus le_rfl h.event h.a0 (by unfold multiplier; positivity) (by rw [show calendar.W = 256 by rfl]; norm_num [multiplier])

theorem self_covers : Covers admissible := fun _ h => h

#print axioms closed
#print axioms restart
#print axioms compared
end Call

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
