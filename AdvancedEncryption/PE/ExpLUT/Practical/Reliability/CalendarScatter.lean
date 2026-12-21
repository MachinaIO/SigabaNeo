import PE.ExpLUT.Practical.Reliability.CalendarWhiteSlice

/-! The masked download recovers precisely the surviving row or an exhausted row, for arbitrary stale buffers. -/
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
set_option maxRecDepth 3300

/-- The resident prefix and both preexisting buffers are caller supplied.
No zeros or other invariant on stale neighboring values are required. -/
structure State where
  resident : ℕ
  scratch : RowC
  initial : ℕ → ℤ

open scoped Classical
variable {ms : Master} {I : Input calendar} (s : State) (w rnd : Slice) (c t : ℕ)

def pick (u : Coordinate calendar) :=
  download ms s.resident c w rnd s.scratch s.initial
    (t*W*N+(FiniteSampler.coordinateOrder calendar u).val)

def scatter (ms : Master) (s : State) (w rnd : Slice) (c t : ℕ) : Option AnchorInt :=
  if ready ms s.resident c w rnd s.scratch t then
    some (pick (ms:=ms) s w rnd c t)
  else none

theorem collect (hm : MasterOf ms I) (ht : t<c) :
    scatter ms s w rnd c t =
      if live w t then gather (expected I w rnd t) else none := by
  rw [scatter]
  by_cases h : live w t = true
  · rw [ite_eq_left h]
    have hr := ready_iff hm ht w rnd s.scratch s.resident
    rw [and_iff_right h,← Preflight.all] at hr
    split
    · rename_i hh
      symm
      apply Batch.gathered.mpr
      intro u
      have hi : (FiniteSampler.coordinateOrder calendar u).val<W*N := by
        rw [coordinate_index]
        exact rect_range (row_lt _) u.2.isLt
      rw [pick,delivered s.initial hi,dite_eq_left hh,PackedSampler.payload,
        ← round_replay hm ht w rnd s.scratch s.resident u]
      have hu := hh.2 _ hi
      generalize roundingPass ms s.resident c w rnd s.scratch t _ = z at hu ⊢
      cases z with
      | none => contradiction
      | some _ => rfl
    · rename_i hn
      have hv := mt hr.mpr hn
      cases he : gather (expected I w rnd t) with
      | none => rfl
      | some z => rw [he] at hv;exact (hv rfl).elim
  · rw [ite_eq_right h,ite_eq_right (fun hd => h hd.1)]

#print axioms collect
end Device

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
