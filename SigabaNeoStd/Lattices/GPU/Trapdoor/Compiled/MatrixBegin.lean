import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeader

/-! # Starting one of four partial dot products, including short rows -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

theorem Setup.viewField (u : Setup b d heap c) (a : ℕ) (ha : a ≤ 1048576)
    (o : ℕ) (ho : o ≤ 40) :
    ofInt 64 ((↑((a+b.field c)%2^64:ℕ):ℤ)+↑o) = a+b.field c+o := by
  have := u.valid.z16 c
  rw [Nat.mod_eq_of_lt (by unfold Plan.field; omega)]
  exact u.param ha o ho

theorem muBase_eq (h : b.Valid) (c : b.Index) :
    (3407872+(b.z c <<< 4)%2^64)%2^64 = b.muBase c := by
  have := h.z16 c
  rw [Nat.add_mod_mod,Nat.shiftLeft_eq,Plan.muBase]
  omega

theorem operands (u : Setup b d heap t.1) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (point 67 (Frame.fields b d t)) P.init
      (point 342 (Frame.operands b d t)) := by
  have a := u.first (t:=t)
  have l := u.viewField 262144 (by decide)
  have r := u.viewField 524288 (by decide)
  refine through (C:=raw_matrix_mul_kernel.body)
    (path:=.block 17 [.load d.l.addr,.load d.l.row,.load d.l.col,.load d.l.inc,.load d.l.w,
      .load d.r.addr,.load d.r.row,.load d.r.col,.load d.r.inc,.load d.r.w] (.branch true .stop)) rfl ?_
  exact path%[2,useParam a.left.base Job.allow (l 0 (by decide)),
    useParam a.left.row Job.allow (l 8 (by decide)),useParam a.left.col Job.allow (l 16 (by decide)),
    useParam a.left.step Job.allow (l 24 (by decide)),1,useParam a.left.size Job.allow (l 32 (by decide)),3,
    useParam a.right.base Job.allow (r 0 (by decide)),useParam a.right.row Job.allow (r 8 (by decide)),
    useParam a.right.col Job.allow (r 16 (by decide)),useParam a.right.step Job.allow (r 24 (by decide)),1,
    useParam a.right.size Job.allow (r 32 (by decide)),rfl,rfl,rfl,kept% 25]

theorem firstTest (u : Setup b d heap t.1) (active : xLane t.2 < b.extent t.1) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.gate b d t) P.init
      (Frame.test b d t (yLane t.2) 0 0 0) := by
  have h := u.valid
  have go : taken (on b t) = true := (taken_bit _).trans (decide_eq_true active)
  have iy := extend_eq (show yLane t.2 < 2^32 from (y4 _).trans (by decide))
  have g : taken (geU 64 (extend (yLane t.2)) b.inner) = decide (b.inner ≤ yLane t.2) := by
    rw [iy,geU_eq ((y4 _).trans (by decide)) (within64 h.leftDims.2),taken_bit]
  rw [Frame.test]
  split
  · rename_i lt
    refine Through.chain (z:=point 67 (Frame.fields b d t)) ?_ ((operands u).chain ?_)
    · refine through (C:=raw_matrix_mul_kernel.body)
        (path:=.branch true (.block 8 [] (.branch false .stop))) rfl ?_
      exact path%[congrArg some go,8,congrArg some (g.trans (decide_eq_false (by omega))),rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (muBase_eq h t.1),kept% 9]
    · refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 8 [] .stop) rfl ?_
      exact path%[8,rfl,rfl,congrArg some iy,kept% 31]
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.branch true (.block 8 [] (.branch true .stop))) rfl ?_
    exact path%[congrArg some go,8,congrArg some (g.trans (decide_eq_true (by omega))),rfl,rfl,
      rfl,rfl,rfl,rfl,congrArg some (muBase_eq h t.1),kept% 9]

theorem inactive (off : ¬xLane t.2 < b.extent t.1) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.gate b d t) P.init (Frame.sum b d t 0) := by
  have g : taken (on b t) = false := (taken_bit _).trans (decide_eq_false off)
  refine through (C:=raw_matrix_mul_kernel.body)
    (path:=.branch false (.branch true (.block 1 [] (.branch true .stop)))) rfl ?_
  exact path%[congrArg some g,rfl,1,rfl,rfl,rfl,kept% 10]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
