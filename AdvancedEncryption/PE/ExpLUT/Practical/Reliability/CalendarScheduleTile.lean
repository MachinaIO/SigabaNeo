import PE.ExpLUT.Practical.Reliability.CalendarTilePrepare

/-! Run every admitted white lane with caller-specified FFT thread order, masked and active paths. -/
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
open PackedSampler FastWords FastTransform SpectralSampler
open PackedRing (AnchorInt)
set_option maxRecDepth 3600

structure Launch (c : ℕ) extends State where
  forward : TransformOrder c
  inverse : TransformOrder c

def sequential (c : ℕ) : TransformOrder c :=
  ⟨linear _,fun _ => linear _⟩

def linearLaunch (c resident : ℕ) (scratch : RowC) (initial : ℕ → ℤ) : Launch c :=
  ⟨⟨resident,scratch,initial⟩, sequential c, sequential c⟩

variable {ms : Master} {I : Input calendar} {c : ℕ} (s : Launch c)
    (l : List Packet) (j : Starts) {t : ℕ}

def values (ms : Master) (s : Launch c) (l : List Packet) (j : Starts) :=
  device ms s.resident (live (white l j)) s.forward s.inverse (whitePass (white l j) s.scratch)

/-- Thread orders and in-place scatter are explicit. The rounding CDT
uses the real limb at the launch address, even on the final partial tile. -/
def ordered (ms : Master) (s : Launch c) (l : List Packet) (j : Starts) (t : ℕ) :
    Option AnchorInt :=
  if live (white l j) t then
    Batch.gaussian (FiniteSampler.coordinateOrder calendar)
      (fun u => roundParams calendarProfile weightWords
        (values ms s l j (t*W*N+(FiniteSampler.coordinateOrder calendar u).val)).re.val)
      l (Signed.atRound (j t+Job.seedCount*384)) some
  else none

theorem ordered_eq (hm : MasterOf ms I)
    (ha : Source.Admitted calendarProfile I.T 21000) (h : j t+B ≤ l.length) (ht : t<c) :
    ordered ms s l j t = Signed.perturb l (j t) I := by
  rw [ordered,Signed.perturb,drawn l j t h]
  by_cases hx : live (white l j) t = true
  · rw [ite_eq_left hx,ite_eq_left hx,Option.bind_some,Signed.rounding]
    have he (u : Coordinate calendar) :
        (values ms s l j (t*W*N+(FiniteSampler.coordinateOrder calendar u).val)).re.val =
          flatCenters 14 calendarBytes I calendarProfile (sampleRow (white l j) t) u :=
      (device_center hm ha s.forward s.inverse s.resident (white l j) s.scratch ht hx u).1
    simp only [he]
  · rw [ite_eq_right hx,ite_eq_right hx,Option.bind_none]

theorem issued_bytes (hm : MasterOf ms I)
    (ha : Source.Admitted calendarProfile I.T 21000) (h : j t+B ≤ l.length) (ht : t<c) :
    ordered ms s l j t = prepare ms s.toState l j c t :=
  (ordered_eq s l j hm ha h ht).trans (prepare_eq l j s.toState hm ha h ht).symm

#print axioms ordered_eq
#print axioms issued_bytes
end Device

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
