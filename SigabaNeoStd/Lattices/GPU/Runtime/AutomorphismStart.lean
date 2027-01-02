import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismGCD

namespace SigabaNeo.Lattices.GPU.Runtime.Automorphism
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5300000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

theorem valid (v : Input) (L : PtxHeapLayout 2 1) : (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 17⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 17⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (ok : v.gcd = 1)
    (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  refine (check h d r).chain ?_
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have lo := u.fixed (j:=1) args rfl (lo_lt (Barrett.reciprocal v.s.period))
  have hi := u.fixed (j:=2) args rfl (hi_lt (Reciprocal.reciprocal_lt v.s.period))
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have ct := congrArg some (size_eq h)
  have step := congrArg some (Regs.step v.call)
  have clz := congrArg some (BitReverse.count_raw v.s.degree)
  simp only [checked,ite_eq_left ok]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i width
      have take := congrArg some (w.trans (decide_eq_true width))
      refine through (path:=.block 13 [.load ((Wide.mu v.s.period).1)] (.branch false
        (.block 9 [.load ((Wide.mu v.s.period).2)] (.branch true (.block 1 []
        .stop))))) (d.code t) ?_
      exact path%[2,lo,10,enter,hi,8,take,1,rfl,rfl,ix,ct,step,clz,kept% 13]
    · rename_i width
      have take := congrArg some (w.trans (decide_eq_false width))
      refine through (path:=.block 13 [.load ((Wide.mu v.s.period).1)] (.branch false
        (.block 9 [.load ((Wide.mu v.s.period).2)] (.branch false (.branch true (.block 1 []
        .stop)))))) (d.code t) ?_
      exact path%[2,lo,10,enter,hi,8,take,rfl,1,rfl,rfl,ix,ct,step,clz,kept% 13]
  · rename_i idle
    have take := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 569 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 13 [.load ((Wide.mu v.s.period).1)] (.branch true
      .stop)) (d.code t) ?_
    exact path%[2,lo,10,take,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Automorphism
