import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileOffset

/-! # Loading four coefficients of the inverse transform -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 6400000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace I

def words1 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (91,1024)::(92,addr (idx b t.2 0))::opened b d t
def cut1 (b : Plan) (d : Job) (t : b.Tiles) := point 103 (words1 b d t)

def words2 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (93,idx b t.2 1)::(95,idx b t.2 1)::(109,4*b.m)::(110,addr (idx b t.2 1))::words1 b d t
def cut2 (b : Plan) (d : Job) (t : b.Tiles) := point 126 (words2 b d t)

def words3 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (111,idx b t.2 2)::(113,idx b t.2 2)::(127,addr (idx b t.2 2))::words2 b d t
def cut3 (b : Plan) (d : Job) (t : b.Tiles) := point 148 (words3 b d t)

def words4 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (130,idx b t.2 3)::(144,addr (idx b t.2 3))::words3 b d t
def cut4 (b : Plan) (d : Job) (t : b.Tiles) := point 170 (words4 b d t)

theorem load0 (u : Ready true b d heap t.1) :
    let P := b.fast true heap
    Moves P t (d.read b) (item b t.1 t.2 0) P.init (firstBuffer b d true heap)
      (reading b d t) (cut1 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 0 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have win := window (heap:=heap) (κ:=true) t
  have ptr := fromBase win (show idx b t.2 0 < 8192 by omega)
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 12 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 0))]
        (.branch true
      (.block 3 [] .stop)))))
      (.send (item b t.1 t.2 0) false .stop)) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),
    u.atInput (t:=t) hi rfl,rfl,3,rfl,u.putInput (t:=t) (by decide : 0 < 4) ptr (u.inverse hi),True.intro,rfl,
    congrArg some win,congrArg some ptr,kept% 19]

theorem load1 (u : Ready true b d heap t.1) :
    let P := b.fast true heap
    Moves P t (d.read b) (item b t.1 t.2 1) P.init (firstBuffer b d true heap)
      (cut1 b d t) (cut2 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 1 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have e := show next b t.2 = idx b t.2 1 by rw [next_eq h,idx,Nat.mul_one]
  have ix := inIndex_eq h hi e
  have step := scaledOffset_eq (show b.m < 8192 by omega)
  have ptr := adjacentAddr b t.2 (k:=0) (hi.trans_le (by omega)) rfl step
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 15 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 1))]
        (.branch true
      (.block 2 [] .stop)))))
      (.send (item b t.1 t.2 1) false .stop)) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[3,byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),
    u.atInput (t:=t) hi ix,rfl,2,rfl,u.putInput (t:=t) (by decide : 1 < 4) ptr (u.inverse hi),True.intro,rfl,
    congrArg some e,congrArg some ix,congrArg some step,congrArg some ptr,kept% 21]

theorem load2 (u : Ready true b d heap t.1) :
    let P := b.fast true heap
    Moves P t (d.read b) (item b t.1 t.2 2) P.init (firstBuffer b d true heap)
      (cut2 b d t) (cut3 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 2 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have e := advanceIndex_eq h t.2 (by decide : 1+1 < 4)
  have ix := inIndex_eq h hi e
  have ptr := adjacentAddr b t.2 (k:=1) (hi.trans_le (by omega)) rfl rfl
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 15 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 2))]
        (.branch true
      (.block 1 [] .stop)))))
      (.send (item b t.1 t.2 2) false .stop)) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[3,byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),
    u.atInput (t:=t) hi ix,rfl,1,rfl,u.putInput (t:=t) (by decide : 2 < 4) ptr (u.inverse hi),True.intro,rfl,
    congrArg some e,congrArg some ix,congrArg some ptr,kept% 25]

theorem load3 (u : Ready true b d heap t.1) :
    let P := b.fast true heap
    Moves P t (d.read b) (item b t.1 t.2 3) P.init (firstBuffer b d true heap)
      (cut3 b d t) (cut4 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 3 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have e := advanceIndex_eq h t.2 (by decide : 2+1 < 4)
  have ix := inIndex_eq h hi e
  have ptr := adjacentAddr b t.2 (k:=2) (hi.trans_le (by omega)) rfl rfl
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read
      (.block 15 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 3))]
        (.branch true
      (.block 1 [] .stop)))))
      (.send (item b t.1 t.2 3) false .stop)) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[3,byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),
    u.atInput (t:=t) hi ix,rfl,1,rfl,u.putInput (t:=t) (by decide : 3 < 4) ptr (u.inverse hi),True.intro,rfl,
    congrArg some ix,congrArg some ptr,kept% 28]

end I

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
