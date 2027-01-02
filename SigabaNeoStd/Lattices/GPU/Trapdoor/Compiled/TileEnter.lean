import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileDispatch

/-! # Dispatch into the two butterfly bodies -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace F

def pairRegs (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) : Bindings :=
  let s := gap b false r
  (251,s+1)::(407,s)::(410,mask s)::
  (412,mask (s+1))::(413,b.n.log2-(s+1))::(415,1*2^s)::after b d t r
def pairAt (b : Plan) (d : Job) (t : b.Tiles) (r g : ℕ) :=
  point 483 ((416,g)::pairRegs b d t r)

def quadRegs (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) : Bindings :=
  let s := gap b false r
  (251,s+2)::(269,s)::(272,mask s)::(274,1*2^s)::(276,2*2^s)::
  (278,3*2^s)::(280,mask (s+2))::(281,b.n.log2-(s+2))::
  (284,mask (s+1))::(285,b.n.log2-(s+1))::(286,t.2)::after b d t r
def quadAt (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) :=
  point 345 (quadRegs b d t r)

theorem startPair (x : Round b false r 1) (t : b.Tiles) :
    Through (b.fast false heap) t blank blank M (entered b d t r) M (pairAt b d t r t.2) := by
  have isOne : shortBit (Tile.bits false r) = true := by rw [x.width];rfl
  have factor := (congrArg (shl 1) x.one).trans (timesStride x.level (by decide))
  refine through (C:=ntt_forward_kernel.body)
    (path:=.block 2 [] (.branch true (.block 2 [] (.branch false (.block 9 [] .stop))))) rfl ?_
  exact path%[2,congrArg some isOne,2,congrArg some (x.small t.2),9,rfl,rfl,rfl,congrArg some x.sum,congrArg some x.one,
    congrArg some (congrArg mask x.one),congrArg some (congrArg mask x.sum),congrArg some x.forwardLess,
    congrArg some factor,kept% 21]

theorem startQuad (x : Round b false r 2) (t : b.Tiles) :
    Through (b.fast false heap) t blank blank M (entered b d t r) M (quadAt b d t r) := by
  have notOne : shortBit (Tile.bits false r) = false := by rw [x.width];rfl
  have isTwo : longBit (Tile.bits false r) = false := by rw [x.width];rfl
  have one := (congrArg (shl 1) x.two).trans (timesStride x.level (by decide))
  have two := (congrArg (shl 2) x.two).trans (timesStride x.level (by decide))
  have three := (congrArg (shl 3) x.two).trans (timesStride x.level (by decide))
  refine through (C:=ntt_forward_kernel.body)
    (path:=.block 2 [] (.branch false (.block 1 [] (.branch false (.block 2 [] (.branch false (.block 17 [] .stop))))))) rfl ?_
  exact path%[2,congrArg some notOne,1,congrArg some isTwo,2,congrArg some (x.eligible t.2),17,rfl,rfl,
    congrArg some x.sum,congrArg some x.two,congrArg some (congrArg mask x.two),congrArg some one,
    congrArg some two,congrArg some three,congrArg some (congrArg mask x.sum),congrArg some x.forwardLess,
    congrArg some (congrArg mask x.mid),congrArg some (x.less (by decide : 1 ≤ 2) x.mid),rfl,kept% 21]

end F

namespace I

def pairRegs (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) : Bindings :=
  let s := gap b true r
  (302,s+1)::(306,mask s)::
  (308,mask (s+1))::(309,b.n.log2-(s+1))::(310,1*2^s)::loopRegs b d t r
def pairAt (b : Plan) (d : Job) (t : b.Tiles) (r g : ℕ) :=
  point 354 ((311,g)::pairRegs b d t r)

def quadRegs (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) : Bindings :=
  let s := gap b true r
  (164,t.2)::(165,s+2)::(166,s+1)::
  (168,b.n.log2-(s+2))::(170,mask (s+2))::(171,b.n.log2-(s+1))::
  (173,mask (s+1))::(175,3*2^s)::(177,2*2^s)::
  (179,1*2^s)::(181,mask s)::loopRegs b d t r
def quadAt (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) :=
  point 216 (quadRegs b d t r)

theorem startPair (x : Round b true r 1) (t : b.Tiles) :
    Through (b.fast true heap) t blank blank M (entered b d t r) M (pairAt b d t r t.2) := by
  have isOne : shortBit (inverseBits r) = true := by rw [x.inverse];rfl
  have y := x.next (by decide : 1 ≤ 1)
  refine through (C:=ntt_inverse_kernel.body)
    (path:=.block 4 [] (.branch true (.block 1 [] (.branch false (.block 10 [] .stop))))) rfl ?_
  exact path%[4,congrArg some isOne,1,congrArg some (x.small t.2),10,rfl,rfl,rfl,congrArg some y,rfl,
    congrArg some (congrArg mask y),congrArg some (x.less le_rfl y),
    congrArg some (timesStride x.level (by decide : 1 ≤ 3)),kept% 23]

theorem startQuad (x : Round b true r 2) (t : b.Tiles) :
    Through (b.fast true heap) t blank blank M (entered b d t r) M (quadAt b d t r) := by
  have notOne : shortBit (inverseBits r) = false := by rw [x.inverse];rfl
  have isTwo : longBit (inverseBits r) = false := by rw [x.inverse];rfl
  have y := x.next (by decide : 1 ≤ 2)
  have z := x.next (by decide : 2 ≤ 2)
  refine through (C:=ntt_inverse_kernel.body)
    (path:=.block 4 [] (.branch false (.block 1 [] (.branch false (.block 1 [] (.branch false (.block 18 [] .stop))))))) rfl ?_
  exact path%[4,congrArg some notOne,1,congrArg some isTwo,1,congrArg some (x.eligible t.2),18,rfl,rfl,rfl,
    congrArg some z,congrArg some y,congrArg some (x.less le_rfl z),congrArg some (congrArg mask z),
    congrArg some (x.less (by decide : 1 ≤ 2) y),congrArg some (congrArg mask y),
    congrArg some (timesStride x.level (by decide : 3 ≤ 3)),
    congrArg some (timesStride x.level (by decide : 2 ≤ 3)),
    congrArg some (timesStride x.level (by decide : 1 ≤ 3)),rfl,kept% 23]

end I

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
