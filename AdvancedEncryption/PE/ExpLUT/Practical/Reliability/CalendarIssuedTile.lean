import PE.ExpLUT.Practical.Reliability.CalendarWave

/-! The packed key disk contains exactly the columns of the first successful signed equation and cutoff checks. -/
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
open PackedSampler
open PackedRing (AnchorInt Memory)
set_option maxRecDepth 3400
variable (s : Plan) (r : ℕ) (l : List Packet) (K : PK calendar) (T : Trap calendar)
  (Y : Fin calendar.W → Memory) {ms : Master}

theorem wave_eq (hm : MasterOf ms (⟨0,T,0⟩ : Input calendar))
    (ha : Call.admissible T) (hl : keyWords r ≤ l.length) (a : Fin 32) :
    batch s r l K T Y ms a = Block.batch r l K T Y a := by
  unfold batch Block.batch
  refine congrArg gather (funext fun k => ?_)
  let i := Queued.rank.symm (a,k)
  rw [row,Block.rowRun]
  apply complete_congr
  · intro _ hr
    have he := Queued.extent r l i hl ⟨0,hr⟩
    have hh : offsets r a k.val = columnBase r i 0 := by
      rw [offsets,← Queued.rank_address]
    rw [first,ordered_eq _ _ _ hm ha (by rw [hh]; exact he) k.isLt,hh]
    rfl
  · intro t _ ht _
    have he := Queued.extent r l i hl ⟨t,by omega⟩
    exact ordered_eq (s.redraw i t) l (fun _ => columnBase r i t) (t:=0) hm ha he (by decide)

theorem rows_eq (hm : MasterOf ms (⟨0,T,0⟩ : Input calendar))
    (ha : Call.admissible T) (hl : keyWords r ≤ l.length) :
    rows s r l K T Y ms = Block.rows r l K T Y := by
  rw [rows,Block.rows,funext (wave_eq s r l K T Y hm ha hl)]

def issue (ms : Master) :=
  (Block.sample r l).bind fun draws =>
    rows s r l K T (Block.targets K (Block.vector draws)) ms

theorem issue_eq (hm : MasterOf ms (⟨0,T,0⟩ : Input calendar))
    (ha : Call.admissible T) (hl : keyWords r ≤ l.length) :
    issue s r l K T ms = Block.issue r l K T := by
  rw [issue,Block.issue]
  exact congrArg (Option.bind _) (funext fun _ => rows_eq s r l K T _ hm ha hl)

#print axioms issue_eq
end Device

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
