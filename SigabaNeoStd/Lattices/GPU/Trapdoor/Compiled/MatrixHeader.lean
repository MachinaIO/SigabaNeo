import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixMemory

/-! # Computing the block coordinates and the batch size in registers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

theorem atCoeff (h : b.Valid) (t : b.Lanes) :
    (IntOp.wide (b.x t.1) 64+extend (xLane t.2))%2^64 = coord b t := by
  have hx := x64 t.2
  rw [wide_eq (h.x32 _) (by decide),extend_eq (by omega),Nat.mul_comm (b.x _)]
  exact Nat.mod_eq_of_lt (h.coeff64 _ hx)

theorem activeFlag (h : b.Valid) (t : b.Lanes) :
    both (ltU 64 (coord b t) b.n) (ltU 64 (b.row t.1) b.rows) = on b t := by
  have hr := h.row_lt t.1
  rw [coord,ltU_eq (h.coeff64 t.1 (x64 t.2)) (within64 h.degree.2),
    ltU_eq (within64 (hr.trans h.leftDims.1)) (within64 h.leftDims.1),
    both_eq,decide_eq_true hr,Bool.and_true]
  simp only [on,Plan.active b t.1 (x64 t.2)]

theorem header (u : Setup b d heap t.1) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (P.env t).start P.init (point 23 (Frame.head b t)) := by
  have a := u.first (t:=t)
  have h := u.valid
  have z := extend_eq (show b.z t.1 < 2^32 from (h.z16 _).trans (by decide))
  have y : (extend (b.y t.1)+b.offset)%2^64 = b.poly t.1 := by
    rw [extend_eq ((h.y16 _).trans (by decide))]
    exact Nat.mod_eq_of_lt (h.poly64 _)
  refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 23
    [.load 0,.load b.inner,.load b.cols,.load b.cols,.load b.rows,.load b.n,.load b.offset] .stop) rfl ?_
  exact path%[Word.load_param a.transposed Job.allow [],4,Word.load_param a.inner Job.allow [],
    Word.load_param a.cols Job.allow [],Word.load_param a.outCols Job.allow [],
    Word.load_param a.rows Job.allow [],Word.load_param a.n Job.allow [],
    Word.load_param a.offset Job.allow [],12,rfl,rfl,congrArg some y,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,congrArg some z,rfl,rfl,rfl,rfl,
    congrArg some (Nat.mod_eq_of_lt (y4 t.2)),congrArg some (atCoeff h t),True.intro]

theorem findRow (u : Setup b d heap t.1) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (point 23 (Frame.head b t)) P.init
      (point 33 ((31,b.row t.1)::Frame.head b t)) := by
  have h := u.valid
  have a := h.poly64 t.1
  have bnd := h.rightDims.1
  have pos := h.rightDims.2.1
  have g := narrow_test a (within64 bnd)
  by_cases small : b.poly t.1 < 2^32
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 3 [] (.branch true (.block 4 [] .stop))) rfl ?_
    exact path%[3,congrArg some (g.trans (decide_eq_true ⟨small,bnd⟩)),2,
      exact_div32 _ pos bnd,1,rfl,rfl,congrArg some (div32_eq small bnd),kept% 18]
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 3 [] (.branch false (.block 1 [] (.branch true .stop)))) rfl ?_
    exact path%[3,congrArg some (g.trans (decide_eq_false (fun x => small x.1))),
      exact_div 64 _ pos (within64 bnd),rfl,rfl,rfl,congrArg some (quot_eq a (within64 bnd)),kept% 18]

theorem gate (u : Setup b d heap t.1) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (P.env t).start P.init (Frame.gate b d t) := by
  have h := u.valid
  have a := (u.first (t:=t)).dst.modulus
  have hz := h.z16 t.1
  have e : b.z t.1*48%2^64 = b.field t.1 := by
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm]; rfl
  have eq : ofInt 64 ((↑((786432+b.z t.1*48%2^64)%2^64:ℕ):ℤ)+40) = 786432+b.field t.1+40 := by
    rw [e,Nat.mod_eq_of_lt (by unfold Plan.field; omega)]
    exact u.param (by decide) 40 (by decide)
  refine ((header u).chain (findRow u)).chain ?_
  refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 23 [.load d.p] .stop) rfl ?_
  exact path%[7,useParam a Job.allow eq,15,rfl,rfl,congrArg some (activeFlag h t),congrArg some e,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (batch_select u.layout.pos u.bound),rfl,
    congrArg some (col_eq (h.poly64 t.1) b.cols),kept% 7]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
