import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileOutput

/-! # Scaling, untwisting and storing the inverse tile -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace I

def sent1 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 477 (basic b d t)

def sent2 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 551 (basic b d t)

def sent3 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 616 (basic b d t)

def sent4 (b : Plan) (d : Job) (t : b.Tiles) :=
  point 685 (basic b d t)

theorem store0 (u : Ready true b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast true heap) t (readingBack b d t.1) (outgoing b d t.2 0)
      (current b d true heap v) (putRow b d true heap v)
      (drain b d t) (sent1 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 0 < 4)
  have dst := atTarget h.toValid t.1
  have same : taken (AluOp.apply (.setp .eq 32 true) [b.n,b.n]) = true := by
    rw [signed_eq h.n32 h.n32,taken_bit,decide_eq_true rfl]
  have ad := invAddress h.toValid t.1
  have := h.hi
  have win := window (heap:=heap) (κ:=true) t
  have base := fromBase win (show idx b t.2 0 < 8192 by have := idx_lt h t.2 (by decide : 0 < 4);omega)
  have ptr := base
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 6 [.load b.n,
        .load (v (idx b t.2 0))]
        (.branch true
      (.block 37 [.load (b.table t.1+8*(2*b.n)),
        .load (root d.toRow (2*b.n)),
        .load (b.table t.1+8*(2*b.n+1)),
        .load (d.roots (2*b.n+1)/2^32),
        .load (root d.toRow (idx b t.2 0)),
        .load (factor d.toRow b.n (idx b t.2 0)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))))
      (.send (outgoing b d t.2 0) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[byParam a.n paramBack rfl,4,u.sharedOut (t:=t) hi sm ptr,congrArg some same,byParam a.inv paramBack ad.1,1,
    u.invN (t:=t) v,byParam a.fac paramBack ad.2,1,u.scaleFactor (t:=t) v,9,
    u.atRoot (t:=t) hi rfl (keepTable v) tableBack,1,u.atFactor (t:=t) hi rfl (keepTable v) tableBack,7,
    byParam a.dst.row paramBack (dst 8 (by decide)),1,byParam a.dst.base paramBack (dst 0 (by decide)),1,
    byParam a.dst.col paramBack (dst 16 (by decide)),2,byParam a.dst.step paramBack (dst 24 (by decide)),2,
    byParam a.dst.size paramBack (dst 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),rfl,
    u.send (t:=t) sm hi rfl (u.scale_out sm hi),True.intro,rfl,rfl,rfl,kept% 20]

theorem store1 (u : Ready true b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast true heap) t (readingBack b d t.1) (outgoing b d t.2 1)
      (current b d true heap v) (putRow b d true heap v)
      (sent1 b d t) (sent2 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 1 < 4)
  have dst := atTarget h.toValid t.1
  have ad := invAddress h.toValid t.1
  have := h.hi
  have win := window (heap:=heap) (κ:=true) t
  have base := fromBase win (show idx b t.2 0 < 8192 by have := idx_lt h t.2 (by decide : 0 < 4);omega)
  have step := scaledOffset_eq (show b.m < 8192 by have := h.sizeOf;omega)
  have ptr := adjacentAddr b t.2 (k:=0) (hi.trans_le (by omega)) base step
  have e1 : next b t.2 = idx b t.2 1 := by rw [next_eq h,idx,Nat.mul_one]
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 44 [.load (b.table t.1+8*(2*b.n)),
        .load (root d.toRow (2*b.n)),
        .load (b.table t.1+8*(2*b.n+1)),
        .load (d.roots (2*b.n+1)/2^32),
        .load (v (idx b t.2 1)),
        .load (root d.toRow (idx b t.2 1)),
        .load (factor d.toRow b.n (idx b t.2 1)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))
      (.send (outgoing b d t.2 1) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[6,byParam a.inv paramBack ad.1,1,u.invN (t:=t) v,byParam a.fac paramBack ad.2,1,u.scaleFactor (t:=t) v,
    u.sharedOut (t:=t) hi sm ptr,9,u.atRoot (t:=t) hi e1 (keepTable v) tableBack,1,
    u.atFactor (t:=t) hi e1 (keepTable v) tableBack,7,byParam a.dst.row paramBack (dst 8 (by decide)),1,
    byParam a.dst.base paramBack (dst 0 (by decide)),1,byParam a.dst.col paramBack (dst 16 (by decide)),2,
    byParam a.dst.step paramBack (dst 24 (by decide)),2,byParam a.dst.size paramBack (dst 32 (by decide)),1,
    congrArg some (takesFour h.toValid h.four),rfl,u.send (t:=t) sm hi rfl (u.scale_out sm hi),True.intro,rfl,
    rfl,rfl,kept% 20]

theorem store2 (u : Ready true b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast true heap) t (readingBack b d t.1) (outgoing b d t.2 2)
      (current b d true heap v) (putRow b d true heap v)
      (sent2 b d t) (sent3 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 2 < 4)
  have dst := atTarget h.toValid t.1
  have ad := invAddress h.toValid t.1
  have e1 : next b t.2 = idx b t.2 1 := by rw [next_eq h,idx,Nat.mul_one]
  have e2 := indexed h t.2 (by decide : 1+1 < 4) e1
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 40 [.load (b.table t.1+8*(2*b.n)),
        .load (root d.toRow (2*b.n)),
        .load (b.table t.1+8*(2*b.n+1)),
        .load (d.roots (2*b.n+1)/2^32),
        .load (v (idx b t.2 2)),
        .load (root d.toRow (idx b t.2 2)),
        .load (factor d.toRow b.n (idx b t.2 2)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))
      (.send (outgoing b d t.2 2) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[2,byParam a.inv paramBack ad.1,1,u.invN (t:=t) v,byParam a.fac paramBack ad.2,1,u.scaleFactor (t:=t) v,
    u.sharedOut (t:=t) hi sm rfl,9,u.atRoot (t:=t) hi e2 (keepTable v) tableBack,1,
    u.atFactor (t:=t) hi e2 (keepTable v) tableBack,7,byParam a.dst.row paramBack (dst 8 (by decide)),1,
    byParam a.dst.base paramBack (dst 0 (by decide)),1,byParam a.dst.col paramBack (dst 16 (by decide)),2,
    byParam a.dst.step paramBack (dst 24 (by decide)),2,byParam a.dst.size paramBack (dst 32 (by decide)),1,
    congrArg some (takesFour h.toValid h.four),rfl,u.send (t:=t) sm hi rfl (u.scale_out sm hi),True.intro,rfl,
    rfl,rfl,kept% 20]

theorem store3 (u : Ready true b d heap t.1) (sm : Tile.Small v) :
    Moves (b.fast true heap) t (readingBack b d t.1) (outgoing b d t.2 3)
      (current b d true heap v) (putRow b d true heap v)
      (sent3 b d t) (sent4 b d t) := by
  have a := u.lastArgs (t:=t) v
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 3 < 4)
  have dst := atTarget h.toValid t.1
  have ad := invAddress h.toValid t.1
  have e1 : next b t.2 = idx b t.2 1 := by rw [next_eq h,idx,Nat.mul_one]
  have e2 := indexed h t.2 (by decide : 1+1 < 4) e1
  have e3 := indexed h t.2 (by decide : 2+1 < 4) e2
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 41 [.load (v (idx b t.2 3)),
        .load (b.table t.1+8*(2*b.n)),
        .load (root d.toRow (2*b.n)),
        .load (b.table t.1+8*(2*b.n+1)),
        .load (d.roots (2*b.n+1)/2^32),
        .load (root d.toRow (idx b t.2 3)),
        .load (factor d.toRow b.n (idx b t.2 3)),
        .load b.stride,
        .load ((b.limb t.1).dst),
        .load b.stride,
        .load b.w,
        .load b.w]
        (.branch true .stop))
      (.send (outgoing b d t.2 3) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[3,u.sharedOut (t:=t) hi sm rfl,byParam a.inv paramBack ad.1,1,u.invN (t:=t) v,byParam a.fac paramBack ad.2,
    1,u.scaleFactor (t:=t) v,9,u.atRoot (t:=t) hi e3 (keepTable v) tableBack,1,
    u.atFactor (t:=t) hi e3 (keepTable v) tableBack,7,byParam a.dst.row paramBack (dst 8 (by decide)),1,
    byParam a.dst.base paramBack (dst 0 (by decide)),1,byParam a.dst.col paramBack (dst 16 (by decide)),2,
    byParam a.dst.step paramBack (dst 24 (by decide)),2,byParam a.dst.size paramBack (dst 32 (by decide)),1,
    congrArg some (takesFour h.toValid h.four),rfl,u.send (t:=t) sm hi rfl (u.scale_out sm hi),True.intro,rfl,
    rfl,rfl,kept% 20]

theorem exit (t : b.Tiles) :
    Through (b.fast true heap) t blank blank M (sent4 b d t) M (point 687 []) := by
  refine through (C:=ntt_inverse_kernel.body) (path:=.exit) rfl ?_
  exact path%[rfl,rfl,rfl,True.intro]

end I

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
