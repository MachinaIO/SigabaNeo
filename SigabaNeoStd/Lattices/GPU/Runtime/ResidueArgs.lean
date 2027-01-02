import SigabaNeoStd.Lattices.GPU.Runtime.Uniform
import SigabaNeoStd.Lattices.GPU.Runtime.SampleCycle
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeUniformResidueSample

namespace SigabaNeo.Lattices.GPU.Runtime.UniformResidue
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5800000

open Regs Reduction DoubleWord BitOps Sample Runtime.Uniform
local notation "B" => (2^64 : ℕ)
abbrev code := uniformResidueSample_kernel.body

structure Input where
  s : Shape
  trials : ℕ
  x : ℕ → ℕ

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  pos : 0 < v.trials
  limit : v.trials < B

namespace Input
def args (v : Input) := [v.trials]
def call (v : Input) : Invocation 0 :=
  ⟨v.s.count,v.s.params v.args,![],v.s.width,v.s.count,tape v.s.count v.trials v.x,0⟩
def xs (v : Input) := coin v.x v.trials
def choice (v : Input) (i : ℕ) := draw (v.s.q i) (v.xs i) 0 v.trials
def bad (v : Input) (i : ℕ) := (v.choice i).isNone
def value (v : Input) (i : ℕ) := (v.choice i).getD 0 % v.s.q i

def regs (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Bindings :=
  [(23,i),(29,v.s.count),(35,v.call.step),
   (8,L.statusAddr),(9,L.coinsAddr),(10,L.paramsAddr),(11,inverse v.s.degree),
   (12,inverse v.s.limbs),(13,v.s.limbs),(16,v.trials),(28,v.s.degree),
   (32,plus v.s.limbs 10),(36,L.outViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 0 1) : Cycle :=
  if v.s.width = 4 then ⟨39,168,93,84,v.regs L⟩ else ⟨113,168,167,140,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

theorem size_eq (h : Valid v) :
    low (low (low v.s.cols v.s.rows) v.s.limbs) v.s.degree = v.call.work :=
  Regs.count h.shape

theorem valid (v : Input) (L : PtxHeapLayout 0 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 13⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 13⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have coins := r.get (d.io t).tapePtr
  have err := r.get (d.io t).status
  have p2 := r.get (d.io t).outputs
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have trials := u.fixed (j:=0) args rfl h.limit
  have nz := congrArg some ((zero64 h.limit).trans (decide_eq_false h.pos.ne'))
  have cmp := Regs.guard t (size_eq h) h.shape.bound
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.outViewsDescAddr,.load L.coinsAddr,.load L.statusAddr,
     .load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.limbs,.load v.trials,
     .load v.s.cols,.load v.s.rows,.load v.s.degree]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 27 reads (.branch false (.block 7 [.load v.s.width]
        (.branch false (.block 1 [] (.branch true .stop)))))) (d.code t) ?_
      exact path%[p0,p2,coins,err,3,idg,il,limbs,2,trials,7,cols,rows,2,degree,2,enter,word,6,nz,1,
        congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,kept% 10]
    · rename_i hw
      refine through (path:=.block 27 reads (.branch false (.block 7 [.load v.s.width]
        (.branch false (.block 1 [] (.branch false (.branch true .stop))))))) (d.code t) ?_
      exact path%[p0,p2,coins,err,3,idg,il,limbs,2,trials,7,cols,rows,2,degree,2,enter,word,6,nz,1,
        congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,kept% 10]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 168 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 27 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p2,coins,err,3,idg,il,limbs,2,trials,7,cols,rows,2,degree,2,leave,rfl,rfl,
      True.intro]

namespace Input

def active (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) :=
  let q := v.s.q i
  if v.s.width = 4 then
    point 67 ([(50,j),(58,q%B),(60,Barrett.reciprocal q/B),(66,B%q)] ++ v.regs L i)
  else
    point 141 ([(106,j),(114,q%B),(116,Barrett.reciprocal q/B),(122,B%q)] ++ v.regs L i)

def miss (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) :=
  point (if v.s.width = 4 then 78 else 152) (v.regs L i)

def trial (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) :=
  if j < v.trials then v.active L i j else v.miss L i

def stop (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Option ℕ → Thread
  | none => v.miss L i
  | some x =>
    let q := v.s.q i
    if v.s.width = 4 then
      point 81 ([(71,x),(58,q%B),(60,Barrett.reciprocal q/B)] ++ v.regs L i)
    else
      point 155 ([(127,x),(114,q%B),(116,Barrett.reciprocal q/B)] ++ v.regs L i)

def done (v : Input) (L : PtxHeapLayout 0 1) (i x : ℕ) :=
  if v.s.width = 4 then point 87 ((75,x)::v.regs L i) else point 161 ((131,x)::v.regs L i)
end Input

theorem beginDraw (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (v.trial L i 0) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have b := hi.trans (h.shape.bound.trans (by decide : 2^62 < B))
  have q := u.modulus args h.shape b
  have mu := u.reciprocal args h.shape b
  have val := congrArg some (threshold_eq (h.shape.q i).1 (h.shape.q i).2)
  rw [Input.trial,ite_eq_left h.pos,Input.active,Input.cycle]
  split
  ·
    refine through (path:=.block 28 [.load (v.s.q i%B),.load (Barrett.reciprocal (v.s.q i)/B)]
      .stop) (d.code t) ?_
    exact path%[19,q,1,mu,6,rfl,rfl,rfl,rfl,rfl,val,kept% 13]
  ·
    refine through (path:=.block 28 [.load (v.s.q i%B),.load (Barrett.reciprocal (v.s.q i)/B)]
      .stop) (d.code t) ?_
    exact path%[19,q,1,mu,6,rfl,rfl,rfl,rfl,rfl,val,kept% 13]

end SigabaNeo.Lattices.GPU.Runtime.UniformResidue
