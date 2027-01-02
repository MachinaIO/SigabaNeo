import SigabaNeoStd.Lattices.GPU.Runtime.IntegerArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

theorem size_eq (h : Valid v) :
    low (low v.s.cols v.s.rows) v.length = v.call.work := by
  rw [low_eq,low_eq,Nat.mod_mul_mod,mul_comm v.s.cols]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide))

theorem zeroTest (pos : 0 < x) (lim : x < B) :
    AluOp.apply (.setp .eq 64 true) [x,0] = 0 := by
  rw [eq64 lim (by decide),decide_eq_false pos.ne'];rfl

theorem valid (v : Input) (L : PtxHeapLayout v.arity 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 20⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have p3 := r.get (d.io t).scratchPtr
  have w := h.small
  have words := u.byScale (j:=5) args rfl (show v.words < B by omega)
  have length := u.byScale (j:=1) args rfl w.2
  have start := u.byOffset (j:=0) args rfl h.start
  have ilength := u.byOffset (j:=6) args rfl (inverse_lt v.length)
  have nz := congrArg some (zeroTest h.words (by omega))
  have nz' := congrArg some (zeroTest h.shape.limbs h.shape.small.2.2.2.1)
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load L.scratchAddr,
     .load v.s.degree,.load v.s.limbs,.load v.words,.load v.s.cols,.load v.s.rows,.load v.length]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 27 reads (.branch false
      (.block 12 [.load v.start,.load (inverse v.length),.load v.s.width] .stop))) (d.code t) ?_
    exact path%[p0,p1,p2,p3,2,degree,limbs,4,words,8,cols,rows,1,length,2,enter,start,ilength,word,
      9,rfl,rfl,ix,count,stride,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,nz,nz',
      kept% 1]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 988 by unfold Input.cycle;rfl]
    refine through (path:=.block 27 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,p3,2,degree,limbs,4,words,8,cols,rows,1,length,2,leave,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Integers
