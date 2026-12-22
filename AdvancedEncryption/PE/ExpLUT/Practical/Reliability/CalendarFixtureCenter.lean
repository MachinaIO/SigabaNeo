import PE.ExpLUT.Practical.Reliability.CalendarFixtureWhite

/-! The fast test generator drives both physical spectral inputs and rounding draws in the selected transform order. -/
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
namespace Fixture
open Bus Bus.Scalar PackedSampler FastWords FastTransform SpectralSampler
set_option maxRecDepth 3200

variable (r : ℕ) (ids : Ids) (j : Device.Starts)
    {c t : ℕ} (s : Device.Launch c) {ms : Master} {I : Input calendar}

def launch (ms : Master) (s : Device.Launch c) :=
  device ms s.resident (openLane r ids j) s.forward s.inverse (filled r ids j s.scratch)

def positionAt (t : ℕ) (u : Coordinate calendar) :=
  t*W*N+(FiniteSampler.coordinateOrder calendar u).val

theorem lane_eq (hm : MasterOf ms I) (hb : j t+B ≤ keyWords r)
    (ht : t<c) (hw : openLane r ids j t = true) (u : Coordinate calendar) :
    (launch r ids j ms s (positionAt t u)).re.val =
      flatCenters 14 calendarBytes I calendarProfile (sampleRow (Device.white (tapeK r ids) j) t) u := by
  have hg := device_result hm s.forward s.inverse s.resident ht hw
    (held r ids j hb s.scratch hw)
  erw [launch,positionAt,coordinate_index,← Nat.add_assoc,← atCell,hg u.1 u.2]
  rfl

def rounding (ms : Master) (s : Device.Launch c) (t : ℕ) (u : Coordinate calendar) :=
  let x := launch r ids j ms s (positionAt t u)
  let A := roundParams calendarProfile weightWords x.re.val
  let base := j t+Job.seedCount*384
  jobs r ids (ordinary .key base 3 Job.seedCount)
    (FiniteSampler.coordinateOrder calendar u).val (readGaussian A some) 128 0 0

theorem round_eq (hm : MasterOf ms I) (ha : Call.admissible I.T) (hb : j t+B ≤ keyWords r)
    (ht : t<c) (hw : openLane r ids j t = true) (u : Coordinate calendar) :
    rounding r ids j ms s t u = some (Signed.read (tapeK r ids) (j t+Job.seedCount*384)
      I (sampleRow (Device.white (tapeK r ids) j) t) u) := by
  have hi := Shape.calendar_rounding I ha (sampleRow (Device.white (tapeK r ids) j) t) u
  rw [← calendar_centers I ha] at hi
  have hd : (Region.triple (j t+Job.seedCount*384) Job.seedCount).Fits (Bus.limit r .key) := by
    rw [Region.triple_fits,Bus.limit]
    change j t+9666560*384+9666560*384 ≤ keyWords r
    unfold B at hb
    omega
  have hu : (FiniteSampler.coordinateOrder calendar u).val < Job.seedCount := by
    rw [coordinate_index];exact rect_range (row_lt u.1) u.2.isLt
  have he := cdt ids hd ⟨_,hu⟩ _ hi rfl some
  have eq (v : Option ℤ) : v.bind some = v := by cases v <;> rfl
  rw [eq] at he
  simp only [rounding,Fixture.lane_eq r ids j s hm hb ht hw u,weights_loaded.2]
  exact he

def prepared (ms : Master) (s : Device.Launch c) (t : ℕ) : Option PackedRing.AnchorInt :=
  if openLane r ids j t then gather fun u => (rounding r ids j ms s t u).join else none

theorem prepare_eq (hm : MasterOf ms I) (ha : Call.admissible I.T)
    (hb : j t+B ≤ keyWords r) (ht : t<c) :
    prepared r ids j ms s t = Signed.perturb (tapeK r ids) (j t) I := by
  have he : j t+B ≤ (tapeK r ids).length := by
    rw [tapeK,stage_length];exact hb
  rw [prepared,Signed.perturb,Device.drawn _ _ _ he]
  by_cases hw : openLane r ids j t = true
  · rw [ite_eq_left hw,ite_eq_left ((open_eq r ids j hb).mp hw),Option.bind_some,Signed.read_eq]
    refine congrArg gather (funext fun i => ?_)
    rw [round_eq r ids j s hm ha hb ht hw,Option.join_some]
  · rw [ite_eq_right hw,ite_eq_right (mt (open_eq r ids j hb).mpr hw),Option.bind_none]

#print axioms lane_eq
#print axioms round_eq
#print axioms prepare_eq

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
