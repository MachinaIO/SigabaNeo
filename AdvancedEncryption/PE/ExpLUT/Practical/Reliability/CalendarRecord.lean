import PE.ExpLUT.Practical.Reliability.CalendarDecrypt
import PE.ExpLUT.Practical.Reliability.CalendarGenerate

/-! Relate the byte-level readback of a singleton batch to the four serialized finite-stage outputs. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open Call Correctness
set_option maxRecDepth 3000

variable (r : ℕ) (l : List Packet) (K : PK calendar) (T : Trap calendar)

def answer (a : Disk) (q : Query) : Option Bool :=
  (replayBits K (n := 1) (fun _ => q) r l a).map (fun ys => ys 0)

def output (k : Option Disk) (c : Option Query) : Option Bool :=
  k.bind fun a => c.bind (answer r l K a)

/-- Observation in the wire format. The stored signed rows and the
deferred handles remain the operands of decryption. -/
def record (k : Option Disk) (c : Option Query) : Core.Transcript :=
  ((masterCode calendar_fits).code.enc (K,T),
   (keyCode calendar_fits).put (k.bind (materialize r l)),
   (ctCode calendar_fits).put (c.map (ct K)),
   (output r l K k c).toList)

theorem answer_eq (q : Query) {a : Disk} (hi : issue r l K T = some a) :
    answer r l K a q = (materialize r l a).map
      (fun k => decrypt calendar_fits K date k (ct K q)) := by
  rw [answer,read_disk K _ a r l T hi,Option.map_map,Function.comp_def]

theorem empty_eq (c : Option Query) :
    record r l K T none c = serialize calendar_fits date K T none (c.map (ct K)) := by
  rfl

theorem record_eq (c : Option Query) :
    record r l K T (issue r l K T) c =
      serialize calendar_fits date K T (materialized r l K T) (c.map (ct K)) := by
  rw [materialized]
  cases h : issue r l K T with
  | none => exact empty_eq r l K T c
  | some a =>
    obtain ⟨x,_,hx⟩ := issued_coins r l K T h
    cases c with
    | none => rw [record,Option.bind_some,hx];rfl
    | some q =>
      rw [record,output,Option.bind_some,Option.bind_some,Option.bind_some,answer_eq r l K T q h,hx]
      rfl

#print axioms answer_eq
#print axioms record_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
