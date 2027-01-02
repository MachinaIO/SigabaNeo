import SigabaNeoStd.Lattices.GPU.Runtime.Uniform
import SigabaNeoStd.Lattices.GPU.Runtime.SampleFormat
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeUniformIntervalSample

namespace SigabaNeo.Lattices.GPU.Runtime.UniformInterval
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5200000

open Regs Reduction DoubleWord BitOps Sample Runtime.Uniform
local notation "B" => (2^64 : ℕ)
abbrev code := uniformIntervalSample_kernel.body

/-- The lower endpoint is encoded as a two's-complement word. The
cardinality is a natural number so the full signed interval is supported. -/
structure Input where
  s : Shape
  trials : ℕ
  first : ℕ
  span : ℕ
  compact : Bool
  x : ℕ → ℕ

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  trials : 0 < v.trials
  limitTrials : v.trials < B
  span : 0 < v.span
  spanMax : v.span ≤ B

namespace Input
def args (v : Input) := [v.trials,v.first%B,v.span%B,v.compact.toNat,inverse v.span]
def fmt (v : Input) : Sample.Format := ⟨v.s,v.compact,v.args,v.trials,v.x⟩
abbrev call (v : Input) := v.fmt.call
def xs (v : Input) := coin v.x v.trials
def choice (v : Input) (i : ℕ) := draw v.span (v.xs i) 0 v.trials
def bad (v : Input) (i : ℕ) := (v.choice i).isNone
def word (v : Input) (i : ℕ) :=
  match v.choice i with
  | none => 0
  | some x => (v.first+x%v.span)%B
abbrev value (v : Input) := v.fmt.value v.word

def regs (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Bindings :=
  [(24,i),(29,v.fmt.work),(35,v.call.step),(46,B%v.span),
   (8,L.statusAddr),(9,L.paramsAddr),(10,inverse v.s.degree),(11,v.s.limbs),
   (14,tailAddr L.paramsAddr v.s.limbs),(15,v.trials),(16,v.span%B),(17,inverse v.span),
   (28,v.s.degree),(31,v.s.width),(32,neg64 (v.span%B)),(36,plus v.s.limbs 10),
   (37,L.outViewsDescAddr),(39,v.first%B),(43,L.coinsAddr)]

def cycle (v : Input) (L : PtxHeapLayout 0 1) : Cycle :=
  ⟨137,253,168,142,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

theorem Valid.pos (h : Valid v) : 0 < v.fmt.work := Sample.Format.pos h.shape
theorem Valid.limit (h : Valid v) : v.fmt.work < 2^62 := Sample.Format.limit h.shape
theorem size_eq (h : Valid v) :
    low (low v.s.cols v.s.rows) v.s.degree = v.call.work :=
  Sample.Format.size_eq (p:=v.fmt) h.shape

theorem rawThreshold (h : Valid v) :
    modWord (neg64 (v.span%B)) (v.span%B) (inverse v.span) = B%v.span := by
  rw [← upper];exact threshold_eq h.span h.spanMax

theorem word_lt (v : Input) (i : ℕ) : v.word i < B := by
  rw [Input.word];split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem valid (v : Input) (L : PtxHeapLayout 0 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 19⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have coins := r.get (d.io t).tapePtr
  have err := r.get (d.io t).status
  have p2 := r.get (d.io t).outputs
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have trials := u.fixed (j:=0) args rfl h.limitTrials
  have span := u.fixed (j:=2) args rfl (Nat.mod_lt v.span (by decide : 0 < B))
  have iv := u.fixed (j:=4) args rfl (inverse_lt v.span)
  have first := u.viaTail (j:=1) args rfl (Nat.mod_lt v.first (by decide : 0 < B))
  have nz := congrArg some ((zero64 h.limitTrials).trans (decide_eq_false h.trials.ne'))
  have thr := congrArg some (rawThreshold h)
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.outViewsDescAddr,.load L.coinsAddr,.load L.statusAddr,
     .load (inverse v.s.degree),.load v.s.limbs,.load v.trials,.load (v.span%B),
     .load (inverse v.span),.load v.s.cols,.load v.s.rows,.load v.s.degree]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 27 reads (.branch false (.block 8 [.load v.s.width]
      (.branch false (.block 8 [.load (v.first%B)] (.branch true .stop)))))) (d.code t) ?_
    exact path%[p0,p2,coins,err,2,idg,limbs,3,trials,span,iv,7,cols,rows,1,degree,2,enter,word,7,
      nz,first,7,rfl,rfl,rfl,ix,count,stride,thr,kept% 15]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 253 by unfold Input.cycle;rfl]
    refine through (path:=.block 27 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p2,coins,err,2,idg,limbs,3,trials,span,iv,7,cols,rows,1,degree,2,leave,rfl,rfl,
      True.intro]

namespace Input

def miss (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) := point 149 (v.regs L i)
def trial (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) :=
  if j < v.trials then point 139 ([(124,j),(123,low i v.trials)] ++ v.regs L i)
  else v.miss L i
def stop (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Option ℕ → Thread
  | none => v.miss L i
  | some x => point 152 ((128,x)::v.regs L i)
def done (v : Input) (L : PtxHeapLayout 0 1) (i x : ℕ) := point 159 ((69,x)::v.regs L i)

end Input

def shifted (x f q : ℕ) :=
  let r := residual x (q%B) (inverse q)
  plus (plus r (f%B)) (IntOp.choose 0 (neg64 (q%B)) (IntOp.ltU 64 r (q%B)))

open Mod64 in
theorem shifted_eq {x : ℕ} (h : Valid v) (hx : x < B) :
    shifted x v.first v.span = (v.first+x%v.span)%B := by
  rw [← norm_eq hx h.span h.spanMax,Reduction.norm,upper,modWord]
  apply Mod64.eq (plus_lt ..) (Nat.mod_lt _ (by decide))
  have l : Reduction.residual x (v.span%B) (inverse v.span) < B := minus_lt ..
  rw [IntOp.ltU_eq l (Nat.mod_lt _ (by decide : 0 < B)),IntOp.choose_eq,
    IntOp.choose_eq]
  split <;> simp only [cast_plus,cast_minus,cast_neg,cast_mod,Nat.cast_add,Nat.cast_zero] <;> ring

end SigabaNeo.Lattices.GPU.Runtime.UniformInterval
