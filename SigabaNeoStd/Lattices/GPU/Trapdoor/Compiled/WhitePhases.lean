import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteAreas
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteAccepted

/-! # Both warp votes with all allowed register outcomes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 4300000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Round

def At (a : Round p) (f : Round p → p.Id → Thread) (u : p.Id) (s : Thread) :=
  Scalar.Live s (f a u)

theorem firstVote (f : Input p heap a.tape x.mem) (v : a.Valid) (hk : a.row < 2*p.blocks)
    (prior : LaneSet (p.prog heap) (members a.row) p.common W x x.mem (a.At top))
    (free : ∀ l, W l → ¬p.common l) :
    Phase (p.prog heap) a.row (p.reads a.row) W x x.mem (a.At voted) := by
  obtain ⟨wr,d,go⟩ := prior
  have cover := (p.geometry heap).cover hk
  have vote : Phase (p.prog heap) a.row (p.reads a.row) W x x.mem
      (Voted tie a.ties (a.At tentative)) := by
    refine Ballot.collect (fun _ _ => rfl) cover (fun _ => p.common) wr
      (fun _ _ _ => Or.inl) d.cover ?_ ?_ ?_ (fun _ _ _ => rfl)
    · rintro t u ht hu l m (e|e)
      · exact (free _ (d.sub ht m) e).elim
      · exact d.unique t u ht hu l m e
    · intro t ht
      obtain ⟨y,g,hy⟩ := go t ht
      obtain ⟨z,q,hz⟩ := prepare (N:=x.mem) f v t y hy
      exact .plain (g.after q (fun l h => free l (d.sub ht h))) hz
    · intro t s _ h
      rw [(p.geometry heap).lane_val]
      exact tie_ready h
  apply vote.map
  rintro t s _ ⟨z,h,rfl⟩
  exact tie_cast h

theorem secondVote (f : Input p heap a.tape M) (v : a.Valid) (hk : a.row < 2*p.blocks)
    (room : a.spent ≤ p.s.sampling.whiteTies) :
    ∃ N : Mem, (∀ l, ¬p.workspace a.row l → M l = N l) ∧
      ∀ y : p.Id → Thread, (∀ u, members a.row u → a.At voted u (y u)) →
        Phase (p.prog heap) a.row (p.reads a.row) (p.workspace a.row) ⟨y,M⟩ N
          (a.At ranked) := by
  choose image go using second f v room
  have d := p.workOwners a.row
  obtain ⟨N,miss,eq⟩ := d.combine M image
  refine ⟨N,miss,fun y hy => ?_⟩
  have cover := (p.geometry heap).cover hk
  have vote : Phase (p.prog heap) a.row (p.reads a.row) (p.workspace a.row) ⟨y,M⟩ N
      (Voted acceptVote a.accept (a.At accepted)) := by
    refine Ballot.collect (fun _ _ => rfl) cover inputLane localFrame
      (fun t ht _ h => h.imp id (d.sub ht)) d.cover ?_ ?_ ?_ (fun l _ => miss l)
    · rintro t u ht hu l m ((e|e)|e)
      · exact (Plan.work_free (p:=p) (Depot.region.private m) e).elim
      · exact d.unique t u ht hu l m e
      · exact d.unique t u ht hu l m e
    · exact fun t ht => (go t _ (hy t ht)).change (eq t ht)
    · intro t s _ h
      rw [(p.geometry heap).lane_val]
      exact accept_ready h
  apply vote.map
  rintro t s _ ⟨z,h,rfl⟩
  exact accept_cast h

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
