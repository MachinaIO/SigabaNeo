import PE.ExpLUT.Practical.Reliability.CalendarTile
import PE.ExpLUT.Practical.Reliability.CalendarGadgetWord

/-! The complete indexed GPV launch model publishes exactly the two signed finite-protocol digits for each lane. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Twin
open FastWords
set_option maxRecDepth 2300

variable (l : List Packet) (v : Compact.R calendar) (j : ℕ)

/-- The C++ pair writes the low signed remainder and the high digit,
at offsets 2*limb and 2*limb+1 in coefficient order. -/
def digit (i : Lane) (w : Z) (place : Place calendar) : ℤ :=
  if place.val = 0 then lastWord (word v i w) else w.2

def unpack (u : Lane → Z) : Digits calendar := fun a k =>
  let e := (layout calendarProfile.ok).symm a
  digit v (e.1,k) (u (e.1,k)) e.2

theorem coordinate (i : Lane) (a : Place calendar) :
    (layout calendarProfile.ok (i.1,a)).val * calendar.n + i.2.val =
      i.1.val*(2*32768)+(a.val*32768+i.2.val) := by
  change (a.val+2*i.1.val)*32768+i.2.val = _
  ring

theorem local_state (u : Lane → Z) (i : Lane) (a : Place calendar) :
    finishDigit v (put empty i (u i)) i.1 a i.2 = finishDigit v (realize u) i.1 a i.2 := by
  have ha (b : Place calendar) :
      (put empty i (u i)).a i.1 b i.2 = (realize u).a i.1 b i.2 := by
    have hb : b.val < 2 := b.isLt
    by_cases e : b.val = 0
    · rw [canonical empty (fun _ _ _ _ => rfl) i (u i) _ _ _ e]
      simp [realize,e]
    · have he : b = (hi i).2.2 := Fin.ext (by change b.val = 1;omega)
      rw [he]
      exact (congrArg Prod.snd (get_put empty i i (u i))).trans
        (by rw [ite_eq_left rfl];rfl)
  have ht : (put empty i (u i)).t i.1 i.2 = (realize u).t i.1 i.2 :=
    (congrArg Prod.fst (get_put empty i i (u i))).trans (by rw [ite_eq_left rfl];rfl)
  simp only [finishDigit,liftValue,ha,ht]

theorem unpack_eq (hl : j+calendar.n*calendar.tau*384 ≤ l.length) {u : Lane → Z}
    (h : calls l v j = some u) :
    unpack v u = finish calendarProfile.ok v (realize u) := by
  funext a k
  let e := (layout calendarProfile.ok).symm a
  let i : Lane := (e.1,k)
  have hq : both l v j i = some (u i) := by
    rw [← run]
    exact GeneratedKey.gather_at _ h i
  change (digit v i (u i) e.2 : ZMod calendar.q) = (finishDigit v (realize u) i.1 e.2 i.2 : ZMod calendar.q)
  refine congrArg (Int.cast (R := ZMod calendar.q)) ?_
  rw [digit]
  split
  · rename_i he
    have hz : e.2 = (lo i).2.2 := Fin.ext he
    exact (final l v j i hl hq).2.2.2.2.1.trans
      ((local_state v u i (lo i).2.2).trans (congrArg (fun t =>
        finishDigit v (realize u) i.1 t i.2) hz.symm))
  · rename_i he
    simp only [finishDigit,he,ite_false,add_zero,realize]

def rows :=
  Batch.tiled 256 (process l v j) (fun _ => (0,0)) order

theorem rows_eq : rows l v j = calls l v j :=
  Batch.result _ _ _ _ cover

def gpuDigits := (rows l v j).map (unpack v)

theorem gpu_eq (hl : j+calendar.n*calendar.tau*384 ≤ l.length) :
    gpuDigits l v j =
      (Job.steps l v (GPV.schedule calendar) ⟨0,0⟩ j).map (finish calendarProfile.ok v) := by
  rw [gpuDigits,rows_eq,← steps_eq]
  cases e : calls l v j with
  | none => rfl
  | some u => exact congrArg some (unpack_eq l v j hl e)

#print axioms coordinate
#print axioms gpu_eq
end Twin

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
