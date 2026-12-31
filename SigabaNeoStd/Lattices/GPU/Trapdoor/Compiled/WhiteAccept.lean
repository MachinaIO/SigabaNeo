import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteRegisters
import SigabaNeoStd.GPU.PTX.Block.Output

/-!
# From a lane's tie ballot to its acceptance ballot

A tied lane loads the triple indexed by its rank. The number of used
triples increases by the number of tied lanes, even on a rejection.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Entry (Params Id machine lane)
open Choice (FiniteLane)

variable {p : Params} {a : Round p} {t : Id p} {s z : Thread} {M N : Mem} {R : WriteSet}

/-- Each lane agrees on the first counter after the vote. -/
structure Judged (a : Round p) (t : Id p) (z : Thread) : Prop where
  hold : a.Holds t z
  value : z.regs 39 =
    some (Offer.signed p.shift (a.second (lane t)).val (a.word (lane t)).val)
  used : z.regs 149 = some a.spent
  reject : z.regs 2019 = some (!(a.votes (lane t))).toNat
  ready : Ballot.accept.Ready a.votes (lane t) z

def source (p : Params) (l : Loc) := ∃ i, p.coins.field 8 i l

def reads (t : Id p) (l : Loc) := source p l ∨ Decision.scratch t l

noncomputable def writes (a : Round p) (t : Id p) :=
  Decision.writes t p.shift (a.second (lane t)) (a.word (lane t))

noncomputable def updated (a : Round p) (t : Id p) (M : Mem) :=
  Decision.image t p.shift (a.second (lane t)) (a.word (lane t)) (a.coins (lane t)) M

theorem writes_scratch {l : Loc} (h : a.writes t l) : Decision.scratch t l := by
  unfold writes Decision.writes at h
  split at h
  · exact h
  · exact False.elim h

theorem Offered.live (h : a.Offered t s) :
    a.Holds t (Ballot.tie.cast a.ties s) ∧
    Decision.Input p.shift (Ballot.tie.cast a.ties s) (a.second (lane t))
      (a.word (lane t)) := by
  obtain ⟨_,_,_,keep⟩ := Ballot.tie_cast h.ready
  exact ⟨h.hold.kept (fun i hi => keep i (hi.trans (by decide)).ne),
    h.input.later (fun i hi => keep i (hi.trans (by decide)).ne)⟩

theorem Offered.over (h : a.Offered t s) (src : Entry.Input p (fun i => (a.tape i).val))
    (v : a.Valid) (ht : Entry.warp t = a.row) (cap : 24 < a.spent) :
    ∃ z, Lane (machine p) t R M M (Ballot.tie.cast a.ties s) z blank ∧
      Abs z 2239 (Overflow.arrived t a.made) := by
  rw [← a.ties_total] at cap
  obtain ⟨z,path,safe,line,keep⟩ := Decision.overflow
    (t := t) (R := R) (M := M) src.bounded.plain (h.start src v ht) cap
  exact ⟨z,path,(h.live.1.kept fun i hi => keep i (hi.trans (by decide))).arrive safe line⟩

theorem load_extra (src : Entry.Input p (fun i => (a.tape i).val))
    (v : a.Valid) (ht : Entry.warp t = a.row) (fit : a.spent ≤ 24)
    (same : ∀ l, source p l → (machine p).init l = M l)
    (tie : a.verdict (lane t) = none) :
    ∀ j < 3, Load ((machine p).env t) (reads t) M (.sp .global) 8
      (p.coins.addr + 8*Tie.triple (a.row*White.row p.shift+reserve p.shift) a.used
        (Ballot.mask a.ties) (2^lane t-1) + 8*j) (Decision.coins (a.coins (lane t)) j) := by
  intro j hj
  have hl := Entry.lane_lt t
  have bound := (a.need _ hl tie).trans_le fit
  have ld := suffix_load (R := source p) src (v.active_lane ht) bound ⟨j,hj⟩
    (fun _ hf => ⟨_,hf⟩)
  rw [ht] at ld
  have eq : (⟨j % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨j,hj⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hj)
  rw [a.triple hl.le,Decision.coins,eq]
  exact ld.transport (fun _ h => .inl h) same

theorem Offered.judge (h : a.Offered t s) (src : Entry.Input p (fun i => (a.tape i).val))
    (v : a.Valid) (ht : Entry.warp t = a.row) (fit : a.spent ≤ 24)
    (same : ∀ l, source p l → (machine p).init l = M l) :
    FiniteLane (machine p) t (reads t) M (a.updated t M)
      (Ballot.tie.cast a.ties s) (a.Judged t) (a.writes t) := by
  obtain ⟨held,fields⟩ := h.live
  have path := Decision.run (t := t) (u := a.coins (lane t)) src.bounded.plain
    (h.start src v ht) fields
    (a.ties_total.trans_le fit) (load_extra src v ht fit same) (fun _ hs => .inr hs)
  rw [a.ties_total,← a.voted] at path
  refine FiniteLane.map path ?_
  intro z e
  exact ⟨held.kept (fun i hi => e.kept i (hi.trans (by decide))),
    (e.kept _ (by decide)).trans fields.value,e.used,e.reject,
    Ballot.accept_ready e.safe e.line e.accept e.mask⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
