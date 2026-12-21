import PE.ExpLUT.Practical.Reliability.CalendarCallback
import PE.ExpLUT.Practical.Reliability.CalendarInjective
import PE.ExpLUT.Practical.Reliability.CalendarPairAgreement
import PE.ExpLUT.Practical.Reliability.CalendarFiveJobs
import PE.ExpLUT.Practical.Reliability.CalendarSingleCalls

/-! The indexed provider determines a unique packet view. Each invocation can be realized by an explicit byte callback. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 3000

/-- A valid invocation fixes identities and one immutable family of
byte replies. This contract puts no probability law on those bytes. -/
structure Channel (r : ℕ) where
  service : Provider
  ids : Ids
  available : ∃ b, Supplies service b r ids

namespace Channel
variable {r : ℕ} (h : Channel r)

/-- Semantic projection onto single packets. The error branch is
unreachable on every selected address, by packet_eq. -/
def packetAt (s : Domain) (id : UInt64) (i : ℕ) : Packet :=
  match h.service ⟨s,id,one i⟩ with
  | .returned _ data => packet data 0
  | _ => fun _ => 0

def view := snapshot h.packetAt h.ids r

theorem packet_eq {b : Bank} (hs : Supplies h.service b r h.ids)
    {s : Domain} {i : ℕ} (hi : i < limit r s) :
    h.packetAt s (h.ids s) i = b s (h.ids s) i := by
  obtain ⟨m,hm,hb⟩ := hs s (one i) (one_safe hi)
  rw [packetAt,hm]
  exact funext (hb (⟨0,Nat.zero_lt_one⟩,⟨0,Nat.zero_lt_one⟩))

theorem snapshot_eq {b : Bank} (hs : Supplies h.service b r h.ids) :
    h.view = snapshot b h.ids r := by
  have he (s : Domain) :
      (fun i : Fin (limit r s) => h.packetAt s (h.ids s) i.val) =
        (fun i : Fin (limit r s) => b s (h.ids s) i.val) :=
    funext fun i => h.packet_eq hs i.isLt
  exact (congrArg (fun ds : (s : Domain) → Fin (limit r s) → Packet =>
    (⟨ds .setup,ds .key,ds .enc⟩ : Buffers r)) (funext he))

theorem reads : Realizes h.service h.ids h.view := by
  obtain ⟨b,hb⟩ := h.available
  rw [h.snapshot_eq hb]
  exact realizes hb

/-- Every possible strided read has the same answer as reading from
the semantic view. Neither history nor the request partition appears. -/
theorem unique (z : Buffers r) : Realizes h.service h.ids z ↔ z = h.view :=
  ⟨fun hz => deterministic hz h.reads,fun e => e.symm ▸ h.reads⟩

def provide (b : Bank) (ids : Ids) (z : Buffers r) : Channel r :=
  ⟨callback (install b ids z),ids,⟨_,callback_ok _ _ _⟩⟩

@[simp] theorem stored (b : Bank) (ids : Ids) (z : Buffers r) :
    (provide b ids z).view = z :=
  ((provide b ids z).unique z).mp (complete b ids z) |>.symm

theorem left (b : Bank) (ids : Ids) :
    Function.LeftInverse (view (r:=r)) (provide b ids) := stored b ids

#print axioms reads
#print axioms stored
end Channel
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
