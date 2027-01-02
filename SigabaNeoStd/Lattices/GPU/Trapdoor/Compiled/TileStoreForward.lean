import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileOutput

/-! # Storing the forward tile -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace F

def sent1 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 552 (basic b d t)

def sent2 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 574 ((471,idx b t.2 1)::basic b d t)

def sent3 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 595 ((487,idx b t.2 2)::(471,idx b t.2 1)::basic b d t)

def sent4 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 616 ((487,idx b t.2 2)::(471,idx b t.2 1)::basic b d t)

theorem store0 (u : Ready false b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast false heap) t (readingBack b d t.1) (outgoing b d t.2 0)
      (current b d false heap v) (putRow b d false heap v)
      (drain b d t) (sent1 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 0 < 4)
  have dst := atTarget h.toValid t.1
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 13 [.load (v (idx b t.2 0)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))
      (.send (outgoing b d t.2 0) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[u.sharedOut (t:=t) hi sm rfl,byParam a.dst.row paramBack (dst 8 (by decide)),1,
    byParam a.dst.base paramBack (dst 0 (by decide)),1,byParam a.dst.col paramBack (dst 16 (by decide)),2,
    byParam a.dst.step paramBack (dst 24 (by decide)),2,byParam a.dst.size paramBack (dst 32 (by decide)),1,
    congrArg some (takesFour h.toValid h.four),rfl,u.send (t:=t) sm hi rfl rfl,True.intro,rfl,rfl,rfl,kept% 16]

theorem store1 (u : Ready false b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast false heap) t (readingBack b d t.1) (outgoing b d t.2 1)
      (current b d false heap v) (putRow b d false heap v)
      (sent1 b d t) (sent2 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 1 < 4)
  have dst := atTarget h.toValid t.1
  have e := fromLane h t.2
  have ix := nextExt h hi e
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 16 [.load (v (idx b t.2 1)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))
      (.send (outgoing b d t.2 1) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[1,u.sharedOut (t:=t) hi sm rfl,2,byParam a.dst.row paramBack (dst 8 (by decide)),1,
    byParam a.dst.base paramBack (dst 0 (by decide)),1,byParam a.dst.col paramBack (dst 16 (by decide)),2,
    byParam a.dst.step paramBack (dst 24 (by decide)),2,byParam a.dst.size paramBack (dst 32 (by decide)),1,
    congrArg some (takesFour h.toValid h.four),rfl,u.send (t:=t) sm hi ix rfl,True.intro,rfl,rfl,rfl,
    congrArg some e,kept% 16]

theorem store2 (u : Ready false b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast false heap) t (readingBack b d t.1) (outgoing b d t.2 2)
      (current b d false heap v) (putRow b d false heap v)
      (sent2 b d t) (sent3 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 2 < 4)
  have dst := atTarget h.toValid t.1
  have e := advanceIndex_eq h t.2 (by decide : 1+1 < 4)
  have ix := nextExt h hi e
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 15 [.load (v (idx b t.2 2)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))
      (.send (outgoing b d t.2 2) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[u.sharedOut (t:=t) hi sm rfl,2,byParam a.dst.row paramBack (dst 8 (by decide)),1,
    byParam a.dst.base paramBack (dst 0 (by decide)),1,byParam a.dst.col paramBack (dst 16 (by decide)),2,
    byParam a.dst.step paramBack (dst 24 (by decide)),2,byParam a.dst.size paramBack (dst 32 (by decide)),1,
    congrArg some (takesFour h.toValid h.four),rfl,u.send (t:=t) sm hi ix rfl,True.intro,rfl,rfl,rfl,
    congrArg some e,kept% 17]

theorem store3 (u : Ready false b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast false heap) t (readingBack b d t.1) (outgoing b d t.2 3)
      (current b d false heap v) (putRow b d false heap v)
      (sent3 b d t) (sent4 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 3 < 4)
  have dst := atTarget h.toValid t.1
  have e := advanceIndex_eq h t.2 (by decide : 2+1 < 4)
  have ix := nextExt h hi e
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 15 [.load (v (idx b t.2 3)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))
      (.send (outgoing b d t.2 3) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[u.sharedOut (t:=t) hi sm rfl,2,byParam a.dst.row paramBack (dst 8 (by decide)),1,
    byParam a.dst.base paramBack (dst 0 (by decide)),1,byParam a.dst.col paramBack (dst 16 (by decide)),2,
    byParam a.dst.step paramBack (dst 24 (by decide)),2,byParam a.dst.size paramBack (dst 32 (by decide)),1,
    congrArg some (takesFour h.toValid h.four),rfl,u.send (t:=t) sm hi ix rfl,True.intro,rfl,rfl,rfl,kept% 18]

theorem exit (t : b.Tiles) :
    Through (b.fast false heap) t blank blank M (sent4 b d t) M (point 618 []) := by
  refine through (C:=ntt_forward_kernel.body) (path:=.exit) rfl ?_
  exact path%[rfl,rfl,rfl,True.intro]

end F

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
