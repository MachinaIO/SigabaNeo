import PE.ExpLUT.Practical.Reliability.CalendarFixtureCenter
import PE.ExpLUT.Practical.Reliability.CalendarFixtureExtension

/-! Generated KeyGen with per-lane local words in every white, rounding, gadget and extension draw. -/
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
open Bus
set_option maxRecDepth 3200

variable (s : Device.Plan) (r : ℕ) (ids : Ids)
    (K : PK calendar) (T : Trap calendar) (Y : Fin calendar.W → PackedRing.Memory)

def seeds (ms : PackedSampler.Master) (a : Fin 32) (k : Fin 8) (t : ℕ) :=
  let i := Queued.rank.symm (a,k)
  if t = 0 then prepared r ids (Device.offsets r a) ms (s.initial a) k.val
  else prepared r ids (fun _ => columnBase r i t) ms (s.redraw i t) 0

def batch (ms : PackedSampler.Master) (a : Fin 32) :=
  gather fun k =>
    let i := Queued.rank.symm (a,k)
    let first := seeds s r ids ms a k
    Queued.complete first (fun t => endRow r ids (columnBase r i t) K T (Y i)) (first 0) 0 r

def rows (ms : PackedSampler.Master) :=
  (gather (batch s r ids K T Y ms)).map fun z i => z (Queued.rank i).1 (Queued.rank i).2

def issue (ms : PackedSampler.Master) :=
  (samples r ids).bind fun x => rows s r ids K T (Block.targets K (Block.vector x)) ms

variable {ms : PackedSampler.Master}
theorem seeds_eq (hm : PackedSampler.MasterOf ms (⟨0,T,0⟩ : Input calendar))
    (ha : Call.admissible T) (a : Fin 32) (k : Fin 8) (t : Fin r) :
    seeds s r ids ms a k t =
      Block.prepare (tapeK r ids) (columnBase r (Queued.rank.symm (a,k)) t) T := by
  let i := Queued.rank.symm (a,k)
  have he : columnBase r i t+B ≤ keyWords r := Region.column_limit i t
  rw [seeds]
  by_cases h : t.val = 0
  · have hh : Device.offsets r a k.val = columnBase r i t := by
      rw [Device.offsets,← Queued.rank_address,h]
    rw [ite_eq_left h,prepare_eq r ids _ _ hm ha (by rw [hh];exact he) k.isLt,hh]
    rfl
  · rw [ite_eq_right h]
    exact prepare_eq r ids (fun _ => columnBase r i t) (s.redraw i t.val)
      (t:=0) hm ha he (by decide)

theorem batch_eq (hm : PackedSampler.MasterOf ms (⟨0,T,0⟩ : Input calendar))
    (ha : Call.admissible T) (a : Fin 32) :
    batch s r ids K T Y ms a = Block.batch r (tapeK r ids) K T Y a := by
  unfold batch Block.batch
  refine congrArg gather (funext fun k => ?_)
  rw [Queued.complete_eq,Block.row_run]
  simp only [Batch.seek,zero_add]
  refine congrArg (Extension.first r) (funext fun t => ?_)
  rw [seeds_eq s r ids T hm ha a k t,Block.candidate]
  exact congrArg (Option.bind _) (funext fun x => finish_eq ids _ t K T _ x)

theorem issue_eq (hm : PackedSampler.MasterOf ms (⟨0,T,0⟩ : Input calendar))
    (ha : Call.admissible T) :
    issue s r ids K T ms = Block.issue r (tapeK r ids) K T := by
  have hr (V : Fin calendar.W → PackedRing.Memory) :
      rows s r ids K T V ms = Block.rows r (tapeK r ids) K T V := by
    rw [rows,Block.rows,funext (batch_eq s r ids K T V hm ha)]
  rw [issue,samples_eq,Block.issue]
  exact congrArg (Option.bind _) (funext fun x => hr (Block.targets K (Block.vector x)))

#print axioms batch_eq
#print axioms issue_eq

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
