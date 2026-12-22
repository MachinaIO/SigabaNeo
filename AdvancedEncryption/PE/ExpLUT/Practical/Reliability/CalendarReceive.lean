import PE.ExpLUT.Practical.Reliability.CalendarPayload

/-! Keep transport failure separate from sampler exhaustion at the byte-to-word boundary. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
def receive (result : Except Fault Heap) (applyData : Heap → Heap) : Option Heap :=
  match result with
  | .ok bytes => some (applyData bytes)
  | .error _ => none

theorem receive_ok {result : Except Fault Heap} {m : Heap}
    (applyData : Heap → Heap) (h : result = .ok m) :
    receive result applyData = some (applyData m) := by rw [h];rfl

theorem receive_error {result : Except Fault Heap} {e : Fault}
    (applyData : Heap → Heap) (h : result = .error e) :
    receive result applyData = none := by rw [h];rfl
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
