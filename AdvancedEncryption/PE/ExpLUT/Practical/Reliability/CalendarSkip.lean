import PE.ExpLUT.Practical.Reliability.CalendarRetry
import PE.ExpLUT.Practical.Reliability.CalendarExtension

/-! Alignment of the compacted extension sampler with the original five independent reservations. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Batch

/-- A cutoff skips the remaining triples in the current candidate.
Missing input terminates the call. -/
def extension (lim : ℕ) (probe : ℕ → Option (Option ℤ)) (i : ℕ) : Action ℕ ℤ :=
  if 128*5 ≤ i then .abort else
  match probe i with
  | none => .abort
  | some none => .again (i+1)
  | some (some z) => if Cursor.outside lim z then .again ((i/128+1)*128) else .done z

theorem extension_at (lim : ℕ) (probe : ℕ → Option (Option ℤ)) (n i : ℕ) :
    single (extension lim probe) n i = (Cursor.run lim 5 probe n i).join := by
  induction n generalizing i with
  | zero =>
    rw [single,Cursor.run]
    split <;> rfl
  | succ n ih =>
    rw [single,extension,Cursor.run]
    by_cases hi : 128*5 ≤ i
    · rw [ite_eq_left hi,ite_eq_left hi]; rfl
    rw [ite_eq_right hi,ite_eq_right hi]
    cases probe i with
    | none => rfl
    | some z =>
      cases z with
      | none => exact ih _
      | some v =>
        dsimp only
        by_cases hv : Cursor.outside lim v
        · rw [ite_eq_left hv,ite_eq_left hv]; exact ih _
        · rw [ite_eq_right hv,ite_eq_right hv]; rfl

theorem extension_slot (r : ℕ) (l : List Packet) (i : Fin Cursor.slotCount) :
    single (extension Extension.long.cutoff (Cursor.fetch r l i)) 640 0 =
      (Cursor.tryFive r l i).join :=
  extension_at _ _ _ _

#print axioms extension_slot
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
