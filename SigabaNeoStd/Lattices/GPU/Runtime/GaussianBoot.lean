import SigabaNeoStd.Lattices.GPU.Runtime.GaussianFields

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8200000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have coins := r.get (d.io t).tapePtr
  have err := r.get (d.io t).status
  have p2 := r.get (d.io t).outputs
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have precision := scalar32 d t r (j:=1) rfl h.prec
  have scale := u.fixed (j:=2) args rfl (show v.scale < B by have := h.scale;omega)
  have b : v.bound < B := by have := h.bound;omega
  have bound := u.fixed (j:=3) args rfl b
  have center := u.fixed (j:=4) args rfl (Nat.mod_lt v.center (by decide : 0 < B))
  have words := u.fixed (j:=5) args rfl h.words
  have attempts := u.fixed (j:=6) args rfl h.trials
  have compact := u.fixed (j:=7) args rfl (bool_lt v.compact)
  have num := u.fixed (j:=0) args rfl (show v.numerator < B by have := h.numerator;omega)
  obtain ⟨clz,digits⟩ := leadWords b
  have high := congrArg some (congrArg Prod.snd (denom_eq h))
  have low := congrArg some (congrArg Prod.fst (denom_eq h))
  have narrow := congrArg some (cvt_eq (show v.scale < 2^32 by have := h.scale;omega))
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.outViewsDescAddr,.load L.coinsAddr,.load L.statusAddr,
     .load v.s.limbs,.load v.precision,.load v.scale,.load v.bound,.load (v.center%B),.load v.words,
     .load v.attempts,.load v.s.cols,.load v.s.rows,.load v.s.degree]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 26 reads (.branch false
      (.block 19 [.load (inverse v.s.degree),.load v.compact.toNat,.load v.s.width,.load v.numerator]
      (.branch true .stop)))) (d.code t) ?_
    exact path%[p0,p2,coins,err,1,limbs,2,precision,scale,bound,center,words,attempts,6,cols,rows,
      1,degree,2,enter,idg,compact,word,5,num,10,rfl,rfl,rfl,ix,count,congrArg some clz,
      congrArg some digits,high,low,narrow,kept% 18]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 995 by unfold Input.cycle;rfl]
    refine through (path:=.block 26 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p2,coins,err,1,limbs,2,precision,scale,bound,center,words,attempts,6,cols,rows,
      1,degree,2,leave,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
