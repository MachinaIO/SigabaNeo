import PE.ExpLUT.Practical.Reliability.CalendarScatter

/-! Compose the packed FFT, factor and apply launches, inverse FFT, integer rounding and active download. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Device
open PackedSampler FastWords FastTransform SpectralSampler PackedRing
set_option maxRecDepth 3100

def prepare (ms : Master) (s : State) (l : List Packet) (j : Starts) (c t : ℕ) :=
  scatter ms s (white l j) (noise l j) c t

variable {ms : Master} {I : Input calendar} (l : List Packet) (j : Starts) {c t : ℕ}

theorem one (ha : Source.Admitted calendarProfile I.T 21000)
    (h : j t+B ≤ l.length) (hx : live (white l j) t = true) :
    expected I (white l j) (noise l j) t =
      Signed.read l (j t+Job.seedCount*384) I (sampleRow (white l j) t) := by
  funext u
  have hi := Shape.calendar_rounding I ha (sampleRow (white l j) t) u
  rw [← calendar_centers I ha] at hi
  have he := Signed.inside _ _ (Signed.extent _ _ h).1 u
  rw [expected,ite_eq_left hx,Signed.read,
    Window.scalar _ hi (calendarInitialized.rounding _) _ _ he]
  rfl

theorem prepare_eq (s : State) (hm : MasterOf ms I)
    (ha : Source.Admitted calendarProfile I.T 21000) (h : j t+B ≤ l.length) (ht : t<c) :
    prepare ms s l j c t = Signed.perturb l (j t) I := by
  rw [prepare,collect _ _ _ _ _ hm ht,Signed.perturb,drawn l j t h]
  by_cases hx : live (white l j) t = true
  · rw [ite_eq_left hx,ite_eq_left hx,Option.bind_some,one l j ha h hx,Signed.read_eq]
  · rw [ite_eq_right hx,ite_eq_right hx,Option.bind_none]

#print axioms prepare_eq
end Device

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
