import SigabaNeoStd.Lattices.GPU.Runtime.BasisBounds

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8500000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

theorem polys_eq (h : Valid v) : low v.s.cols v.s.rows = v.s.polys := by
  rw [low_eq,mul_comm];exact Nat.mod_eq_of_lt h.shape.small.2.2.2.2.2

theorem stride_eq (h : Valid v) : low v.s.limbs v.s.degree = v.s.stride := by
  rw [low_eq,mul_comm];exact Nat.mod_eq_of_lt h.shape.small.2.2.2.2.1

theorem size_eq (h : Valid v) :
    low (low v.groups (low v.s.cols v.s.rows)) v.length = v.call.work := by
  rw [polys_eq h,low_eq,low_eq,Nat.mod_mul_mod,mul_comm v.groups]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide))

theorem valid (v : Input) (L : PtxHeapLayout 1 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 26⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have p3 := r.get (d.io t).scratchPtr
  have mode := u.byScale (j:=0) args rfl (h.mode.trans (by decide : 4 < B))
  have size := u.byScale (j:=1) args rfl h.fields.1
  have weighted := u.byScale (j:=7) args rfl (bool_lt v.weighted)
  have sources := u.byScale (j:=4) args rfl h.srcLimit
  have groups := u.byScale (j:=9) args rfl h.fields.2.1
  have length := u.byScale (j:=6) args rfl h.fields.2.2.1
  have chunk := u.byOffset (j:=3) args rfl h.chunkLimit
  have start := u.byOffset (j:=5) args rfl h.fields.2.2.2.1
  have ilength := u.byOffset (j:=10) args rfl (inverse_lt v.length)
  have ipolys := u.byOffset (j:=11) args rfl (inverse_lt v.s.polys)
  have width := u.byOffset (j:=2) args rfl h.fields.2.2.2.2
  have polys := congrArg some (polys_eq h)
  have len := congrArg some (stride_eq h)
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load L.scratchAddr,
     .load v.s.limbs,.load v.s.degree,.load v.mode,.load v.limbs,.load v.s.cols,.load v.s.rows,
     .load v.weighted.toNat,.load v.sources,.load v.groups,.load v.length]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 32 reads (.branch false
      (.block 16 [.load v.chunk,.load v.start,.load (inverse v.length),.load (inverse v.s.polys),.load v.s.width,.load v.width]
      .stop))) (d.code t) ?_
    exact path%[p0,p1,p2,p3,1,limbs,degree,4,mode,size,cols,rows,1,weighted,sources,9,groups,1,
      length,2,enter,chunk,start,ilength,ipolys,word,1,width,9,rfl,rfl,ix,count,stride,polys,len,
      kept% 21]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 1654 by unfold Input.cycle;rfl]
    refine through (path:=.block 32 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,p3,1,limbs,degree,4,mode,size,cols,rows,1,weighted,sources,9,groups,1,
      length,2,leave,rfl,rfl,True.intro]


end SigabaNeo.Lattices.GPU.Runtime.Basis
