import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileOffset

/-! # Loading and twisting four coefficients of the forward transform -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 6400000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace F

def words1 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (88,1024)::(89,addr (idx b t.2 0))::(91,addr (idx b t.2 1))::(92,addr (idx b t.2 2))::(93,addr (idx b t.2 3))::opened b d t
def cut1 (b : Plan) (d : Job) (t : b.Tiles) := point 127 (words1 b d t)

def words2 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (112,idx b t.2 1)::words1 b d t
def cut2 (b : Plan) (d : Job) (t : b.Tiles) := point 182 (words2 b d t)

def words3 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (157,idx b t.2 2)::words2 b d t
def cut3 (b : Plan) (d : Job) (t : b.Tiles) := point 236 (words3 b d t)

def words4 (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  words3 b d t
def cut4 (b : Plan) (d : Job) (t : b.Tiles) := point 294 (words4 b d t)

theorem load0 (u : Ready false b d heap t.1) :
    let P := b.fast false heap
    Moves P t (d.read b) (item b t.1 t.2 0) P.init (firstBuffer b d false heap)
      (reading b d t) (cut1 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 0 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have win := window (heap:=heap) (κ:=false) t
  have ptr := fromBase win (show idx b t.2 0 < 8192 by omega)
  have same : taken (AluOp.apply (.setp .eq 32 true) [b.n,b.n]) = true := by
    rw [signed_eq h.n32 h.n32,taken_bit,decide_eq_true rfl]
  have step := scaledOffset_eq (show b.m < 8192 by omega)
  have p1 := adjacentAddr b t.2 (k:=0) ((idx_lt h t.2 (by decide : 1 < 4)).trans_le (by omega)) ptr step
  have p2 := adjacentAddr b t.2 (k:=1) ((idx_lt h t.2 (by decide : 2 < 4)).trans_le (by omega)) p1 step
  have p3 := adjacentAddr b t.2 (k:=2) ((idx_lt h t.2 (by decide : 3 < 4)).trans_le (by omega)) p2 step
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 19 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 []
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 0))]
        (.branch true
      (.block 13 [.load (root d.toRow (idx b t.2 0)),.load (factor d.toRow b.n (idx b t.2 0))] .stop)))))))
      (.send (item b t.1 t.2 0) false .stop)) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),8,congrArg some same,1,
    congrArg some (takesFour h.toValid h.four),u.atInput (t:=t) hi rfl,rfl,2,
    u.atRoot (t:=t) hi rfl (fun _ _ => rfl) tableRead,1,u.atFactor (t:=t) hi rfl (fun _ _ => rfl) tableRead,8,
    rfl,u.putInput (t:=t) (by decide : 0 < 4) ptr (u.forward hi),True.intro,rfl,congrArg some win,
    congrArg some ptr,congrArg some p1,congrArg some p2,congrArg some p3,kept% 18]

theorem load1 (u : Ready false b d heap t.1) :
    let P := b.fast false heap
    Moves P t (d.read b) (item b t.1 t.2 1) P.init (firstBuffer b d false heap)
      (cut1 b d t) (cut2 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 1 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have e := show next b t.2 = idx b t.2 1 by rw [next_eq h,idx,Nat.mul_one]
  have ix := inIndex_eq h hi e
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 15 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 1))]
        (.branch true
      (.block 13 [.load (root d.toRow (idx b t.2 1)),.load (factor d.toRow b.n (idx b t.2 1))] .stop)))))
      (.send (item b t.1 t.2 1) false .stop)) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[3,byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),
    u.atInput (t:=t) hi ix,rfl,2,u.atRoot (t:=t) hi e (fun _ _ => rfl) tableRead,1,
    u.atFactor (t:=t) hi e (fun _ _ => rfl) tableRead,8,rfl,
    u.putInput (t:=t) (by decide : 1 < 4) rfl (u.forward hi),True.intro,rfl,congrArg some e,kept% 23]

theorem load2 (u : Ready false b d heap t.1) :
    let P := b.fast false heap
    Moves P t (d.read b) (item b t.1 t.2 2) P.init (firstBuffer b d false heap)
      (cut2 b d t) (cut3 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 2 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have e := advanceIndex_eq h t.2 (by decide : 1+1 < 4)
  have ix := inIndex_eq h hi e
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 15 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 2))]
        (.branch true
      (.block 13 [.load (root d.toRow (idx b t.2 2)),.load (factor d.toRow b.n (idx b t.2 2))] .stop)))))
      (.send (item b t.1 t.2 2) false .stop)) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[3,byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),
    u.atInput (t:=t) hi ix,rfl,2,u.atRoot (t:=t) hi e (fun _ _ => rfl) tableRead,1,
    u.atFactor (t:=t) hi e (fun _ _ => rfl) tableRead,8,rfl,
    u.putInput (t:=t) (by decide : 2 < 4) rfl (u.forward hi),True.intro,rfl,congrArg some e,kept% 24]

theorem load3 (u : Ready false b d heap t.1) :
    let P := b.fast false heap
    Moves P t (d.read b) (item b t.1 t.2 3) P.init (firstBuffer b d false heap)
      (cut3 b d t) (cut4 b d t) := by
  have a := u.first (t:=t)
  have h := u.h
  have hi := idx_lt h t.2 (by decide : 3 < 4)
  have src := atSource h.toValid t.1
  have := h.hi
  have := h.sizeOf
  have e := advanceIndex_eq h t.2 (by decide : 2+1 < 4)
  have ix := inIndex_eq h hi e
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read
      (.block 15 [.load b.stride,.load ((b.limb t.1).src),.load b.stride,.load b.w,.load b.w]
        (.branch true
      (.block 1 [.load (d.src (idx b t.2 3))]
        (.branch true
      (.block 13 [.load (root d.toRow (idx b t.2 3)),.load (factor d.toRow b.n (idx b t.2 3))] .stop)))))
      (.send (item b t.1 t.2 3) false (.read
        (.branch true .stop) .stop))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false]) ?_
  exact path%[3,byParam a.src.row paramRead (src 8 (by decide)),1,byParam a.src.base paramRead (src 0 (by decide)),1,
    byParam a.src.col paramRead (src 16 (by decide)),2,byParam a.src.step paramRead (src 24 (by decide)),2,
    byParam a.src.size paramRead (src 32 (by decide)),1,congrArg some (takesFour h.toValid h.four),
    u.atInput (t:=t) hi ix,rfl,2,u.atRoot (t:=t) hi e (fun _ _ => rfl) tableRead,1,
    u.atFactor (t:=t) hi e (fun _ _ => rfl) tableRead,8,rfl,
    u.putInput (t:=t) (by decide : 3 < 4) rfl (u.forward hi),True.intro,rfl,rfl,rfl,kept% 25]

end F

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
