import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeader

/-! # Two strided operands per inner iteration -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

variable {s w n : ℕ}

namespace Frame
variable (b : Plan) (d : Job) (t : b.Lanes) (j s w n : ℕ)

def first := point 362 ((277,b.row t.1)::regs b d t j s w n)
def left := point 376 ((290,(d.x (xLane t.2) j).value)::regs b d t j s w n)
def second := point 387
  ((292,b.col t.1+j*b.cols)::(296,j)::(290,(d.x (xLane t.2) j).value)::regs b d t j s w n)
def factors := point 400
  ((307,(d.y (xLane t.2) j).value)::(290,(d.x (xLane t.2) j).value)::regs b d t j s w n)

end Frame

theorem leftRow (u : Setup b d heap t.1) (hj : j < b.inner) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.run b d t j s w n) P.init
      (Frame.first b d t j s w n) := by
  have l := u.leftIndex hj
  have bound := u.leftBound hj
  have h := u.valid.leftDims.2
  have p := u.valid.rightDims.2.2
  have g := narrow_test (l.trans_lt bound) (within64 h)
  by_cases small : (j+b.row t.1*b.inner%2^64)%2^64 < 2^32
  · have eq := (div32_eq small h).trans (show _ = b.row t.1 by rw [l,row_eq hj])
    refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 4 [] (.branch true (.block 4 [] .stop))) rfl ?_
    exact path%[4,congrArg some (g.trans (decide_eq_true ⟨small,h⟩)),2,
      exact_div32 _ p h,1,rfl,rfl,congrArg some eq,kept% 32]
  · have eq := (quot_eq (l.trans_lt bound) (within64 h)).trans (show _ = b.row t.1 by rw [l,row_eq hj])
    refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 4 [] (.branch false (.block 2 [] (.branch true .stop)))) rfl ?_
    exact path%[4,congrArg some (g.trans (decide_eq_false (fun a => small a.1))),1,
      exact_div 64 _ p (within64 h),rfl,rfl,rfl,congrArg some eq,kept% 32]

theorem leftWord (u : Setup b d heap t.1) (hi : xLane t.2 < b.extent t.1) (hj : j < b.inner) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.first b d t j s w n) P.init
      (Frame.left b d t j s w n) := by
  have size := u.layout.left.size
  have g := eq32_iff (show d.l.w < 2^32 by omega) (show 4 < 2^32 by decide)
  have read := u.x (t:=t) hi hj
  have ptr := leftPtr d.l ((u.valid.row_lt t.1).trans u.valid.leftDims.1)
    hj u.valid.leftDims.2 (coord b t)
  by_cases small : d.l.w = 4
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 9 [] (.branch true (.block 1 [.load (d.x (xLane t.2) j).value]
        (.branch true .stop)))) rfl ?_
    exact path%[9,congrArg some (g.trans (decide_eq_true small)),readAt read small ptr,
      rfl,rfl,rfl,kept% 33]
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 9 [] (.branch false (.branch true (.block 1 [.load (d.x (xLane t.2) j).value]
        .stop)))) rfl ?_
    exact path%[9,congrArg some (g.trans (decide_eq_false small)),rfl,
      readAt read (size.resolve_left small) ptr,rfl,rfl,kept% 33]

theorem rightRow (u : Setup b d heap t.1) (hj : j < b.inner) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.left b d t j s w n) P.init
      (Frame.second b d t j s w n) := by
  have r := u.rightIndex hj
  have bound := u.rightBound hj
  have h := u.valid.rightDims.1
  have p := u.valid.rightDims.2.1
  have g := narrow_test (r.trans_lt bound) (within64 h)
  have e := row_eq (u.valid.col_lt t.1) j
  by_cases small : (j*b.cols%2^64+b.col t.1)%2^64 < 2^32
  · have eq := (div32_eq small h).trans (show _ = j by rw [r,e])
    refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 5 [] (.branch true (.block 3 [] .stop))) rfl ?_
    exact path%[5,congrArg some (g.trans (decide_eq_true ⟨small,h⟩)),1,
      exact_div32 _ p h,1,rfl,rfl,congrArg some r,congrArg some eq,kept% 33]
  · have eq := (quot_eq (r.trans_lt bound) (within64 h)).trans (show _ = j by rw [r,e])
    refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 5 [] (.branch false (.block 1 [] (.branch true .stop)))) rfl ?_
    exact path%[5,congrArg some (g.trans (decide_eq_false (fun a => small a.1))),
      exact_div 64 _ p (within64 h),rfl,rfl,rfl,congrArg some r,congrArg some eq,kept% 33]

theorem factors (u : Setup b d heap t.1) (hi : xLane t.2 < b.extent t.1) (hj : j < b.inner) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.run b d t j s w n) P.init
      (Frame.factors b d t j s w n) := by
  refine (((leftRow u hj).chain (leftWord u hi hj)).chain (rightRow u hj)).chain ?_
  have size := u.layout.right.size
  have g := eq32_iff (show d.r.w < 2^32 by omega) (show 4 < 2^32 by decide)
  have read := u.y (t:=t) hi hj
  have ptr := rightPtr d.r (hj.trans u.valid.leftDims.2) (u.valid.col_lt t.1)
    u.valid.rightDims.1 (coord b t)
  by_cases small : d.r.w = 4
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 8 [] (.branch true (.block 1 [.load (d.y (xLane t.2) j).value]
        (.branch true .stop)))) rfl ?_
    exact path%[8,congrArg some (g.trans (decide_eq_true small)),readAt read small ptr,
      rfl,rfl,rfl,kept% 34]
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 8 [] (.branch false (.branch true (.block 1 [.load (d.y (xLane t.2) j).value]
        .stop)))) rfl ?_
    exact path%[8,congrArg some (g.trans (decide_eq_false small)),rfl,
      readAt read (size.resolve_left small) ptr,rfl,rfl,kept% 34]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
