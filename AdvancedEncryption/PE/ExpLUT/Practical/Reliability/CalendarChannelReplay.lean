import PE.ExpLUT.Practical.Reliability.CalendarRoundPackets

/-! Transport the guarded transcript and the indexed source on its domain to the same machine input. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Bus.Channel
open Call Correctness RadixTwo
set_option maxRecDepth 3300
local instance : NeZero calendar.ell := ⟨by decide⟩
variable {r : ℕ} (s : Channel r → Device.Plan) (g : Bool)
    (x : Attr calendar) (b : Bool) (h : Channel r)

def run := Device.execute (s h) g x b h.view
def observe := Device.observe (s h) g x b h.view

theorem final_bit : (run s g x b h).toList = (observe s g x b h).2.2.2 :=
  Device.execute_eq _ _ _ _ _

theorem replay (hg : g = true ∨ ¬excluded h.view) :
    observe s g x b h = Block.observe true x b h.view := by
  rw [observe,Device.observe_eq _ _ _ _ _ hg]
  rcases hg with rfl|hz
  · rfl
  · cases g
    · exact Block.unguarded x b h.view hz
    · rfl

theorem pointwise :
    observe s true x b h =
      (machine Call.admissible r).transcript (wiring calendar_fits Block.date x b) (input h.view) := by
  rw [replay s true x b h (Or.inl rfl),Block.pointwise]

theorem original (hz : ¬excluded h.view) :
    observe s false x b h =
      (calendarProtocol r).transcript (wiring calendar_fits Block.date x b) (input h.view) := by
  rw [observe,Device.observe_eq _ _ _ _ _ (Or.inr hz),Block.original x b h.view hz]

theorem bit (hw : Block.window (x 0).val (x 1).val)
    (hg : g = true ∨ ¬excluded h.view) (v : Bool) (he : run s g x b h = some v) :
    v = b := by
  rw [run,Device.bit_eq _ _ _ _ _ hg] at he
  cases g with
  | true => exact Block.guarded_bit x b hw h.view v he
  | false => exact Block.indexed_bit x b hw h.view (hg.resolve_left (by decide)) v he

/-- Fix the three byte arrays. The provider, invocation IDs, shape of
the gathers, residence prefix, FFT orders and scratch may all vary. -/
theorem insensitive {h' : Channel r} {s' : Channel r → Device.Plan}
    (hg : g = true ∨ ¬excluded h.view) (hv : h.view = h'.view) :
    observe s g x b h = observe s' g x b h' := by
  rw [replay s g x b h hg,replay s' g x b h' (by rw [← hv]; exact hg),hv]

#print axioms pointwise
#print axioms original
#print axioms bit
#print axioms insensitive
end Bus.Channel

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
