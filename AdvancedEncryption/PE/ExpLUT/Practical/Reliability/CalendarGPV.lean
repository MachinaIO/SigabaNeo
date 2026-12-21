import PE.ExpLUT.Practical.Reliability.CalendarWindow
import PE.ExpLUT.Practical.Reliability.CalendarDigit

/-! Finite GPV steps from addressed words, with a derived center bound on each reachable call. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Job
open SpectralSampler Compact IntegerTable

abbrev tabs := generated calendarProfile factors calendarInitialized

def parameters (v : R calendar) (e : GPV.Event calendar) (d : Draws calendar) :=
  digitParams calendarProfile factors v e d

theorem digit_success (v : R calendar) (e : GPV.Event calendar) (d : Draws calendar)
    (l : List Packet) (j : ℕ) (hj : j+384 ≤ l.length) {z : ℤ}
    (hz : FiniteSampler.sample (tabs.gadget v e d) (Window.bits l j 1) = some z)
    (he : e.2.2.val = 0) : z.natAbs ≤ 98 := by
  have hs := Window.support (tabs.gadget v e d) l j hj
  rw [hz] at hs
  have hb := ConcreteRange.narrow (parameters v e d) (calendarInitialized.gadget v e d)
    (calendarSigma e).2 hs
  change |z*(unit:ℤ) - GPV.center v 64 e d| ≤ 97*(unit:ℤ) at hb
  have ht := Shape.zero_size v e d he
  rw [abs_le] at hb
  unfold unit at *
  omega

/-- One reservation per event. The conditional parameters use only
earlier accepted digits in the same lane. -/
def steps (l : List Packet) (v : R calendar) :
    List (GPV.Event calendar) → Draws calendar → ℕ → Option (Draws calendar)
  | [], d, _ => some d
  | e::es, d, j =>
    (Lookup.read (parameters v e d) l j 128).bind fun z =>
      steps l v es (GPV.write e d z) (j+384)

theorem steps_eq (l : List Packet) (v : R calendar)
    (es : List (GPV.Event calendar)) (d : Draws calendar) (j : ℕ)
    (hj : j+es.length*384 ≤ l.length) (hd : Shape.Ready es d) (hn : es.Nodup) :
    steps l v es d j = (FiniteSampler.steps tabs v es d).read (Window.bits l j es.length) := by
  induction es generalizing d j with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons] at hj ⊢
    have h0 : j+384 ≤ l.length := by omega
    have h1 := Window.scalar (parameters v e d) (Shape.digit_size v e hd)
      (calendarInitialized.gadget v e d) l j h0
    have h2 : (Window.bits l j (es.length+1)).take FiniteSampler.width = Window.bits l j 1 := by
      simpa only [Nat.one_mul,db,Nat.add_comm 1] using Window.take l j 1 es.length
    have h3 : (Window.bits l j (es.length+1)).drop FiniteSampler.width =
        Window.bits l (j+384) es.length := by
      simpa only [Nat.one_mul,db,Nat.add_comm 1] using Window.drop l j 1 es.length
    change Lookup.read _ _ _ _ = FiniteSampler.sample (tabs.gadget v e d) _ at h1
    rw [steps,h1,FiniteSampler.steps]
    dsimp only [FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead]
    rw [h2,h3]
    cases hz : FiniteSampler.sample (tabs.gadget v e d) (Window.bits l j 1) with
    | none => rfl
    | some z =>
      exact ih _ _ (by omega) (Shape.ready_write hd (List.nodup_cons.mp hn).1
        (digit_success v e d l j h0 hz)) (List.nodup_cons.mp hn).2

theorem complete (l : List Packet) (v : R calendar) (j : ℕ)
    (hj : j+calendar.n*calendar.tau*384 ≤ l.length) :
    steps l v (GPV.schedule calendar) ⟨0,0⟩ j =
    (FiniteSampler.steps tabs v (GPV.schedule calendar) ⟨0,0⟩).read
      (Window.bits l j (calendar.n*calendar.tau)) := by
  rw [← GPV.schedule_length calendar_algOK] at hj ⊢
  exact steps_eq _ _ _ _ _ hj Shape.first_ready
    ((Gadget.ordered calendar).imp fun {_ _} h eq => (ne_of_lt h) (congrArg _ eq))

#print axioms steps_eq
#print axioms complete
end Job

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
