import PE.ExpLUT.Practical.Reliability.CalendarTableWord

/-! Actual support of both reached draws implies clean fixed-point completion and a bounded signed digit. -/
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

variable (l : List Packet) (v : Compact.R calendar) (j : ℕ) (i : Lane)

def word (a : Z) :=
  updateWord (startWord v i.1 i.2 a.1) (hi i).2.2 a.2

theorem extent (hl : j+calendar.n*calendar.tau*384 ≤ l.length) :
    base j i+384+384 ≤ l.length := by
  have he : (rank i).val < 15*32768 := (rank i).isLt
  change j+32768*30*384 ≤ l.length at hl
  unfold base
  omega

theorem initial :
    SampleG calendar_geometry calendarBytes v i.1 i.2 (lo i).2.2 [(hi i).2.2] empty :=
  calendar_sampleG v i.1 i.2 empty (fun _ => rfl)

theorem second (hl : j+calendar.n*calendar.tau*384 ≤ l.length) {t : ℤ}
    (ht : Lookup.read (Job.parameters v (lo i) empty) l (base j i) 128 = some t) :
    |t| ≤ 99 ∧ TailCalls calendar_geometry calendarBytes v i.1 i.2 (lo i).2.2 [(hi i).2.2]
      (GPV.write (lo i) empty t) (startWord v i.1 i.2 t) :=
  (initial v i).2 t (Checked.reached (initial v i).1
    ((Nat.le_add_right _ _).trans (extent l j i hl)) ht)

theorem final (hl : j+calendar.n*calendar.tau*384 ≤ l.length) {w : Z}
    (h : both l v j i = some w) :
    |w.1| ≤ 99 ∧ |w.2| ≤ 2^20 ∧ Returned (word v i w) v i.1 i.2 (lo i).2.2 (put empty i w) := by
  unfold both at h
  obtain ⟨t,ht,ht'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp ht'
  obtain ⟨ht,hd⟩ := second l v j i hl ht
  rw [TailCalls] at hd
  obtain ⟨hb,he⟩ := hd.2 a (Checked.reached hd.1 (extent l j i hl) ha)
  rw [TailCalls] at he
  exact ⟨ht,hb,he⟩

theorem valid_jobs (hl : j+calendar.n*calendar.tau*384 ≤ l.length) :
    (∀ a : Fin 128, (Lookup.probe (Job.parameters v (lo i) empty)
        l (base j i+3*a.val)).isSome) ∧
    ∀ t, Lookup.read (Job.parameters v (lo i) empty) l (base j i) 128 = some t →
      ∀ a : Fin 128, (Lookup.probe (Job.parameters v (hi i) (GPV.write (lo i) empty t))
        l (base j i+384+3*a.val)).isSome := by
  refine ⟨fun _ => Checked.no_fault (initial v i).1 _ _,?_⟩
  intro t ht a
  have he := (second l v j i hl ht).2
  rw [TailCalls] at he
  exact Checked.no_fault he.1 _ _

#print axioms final
#print axioms valid_jobs
end Twin

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
