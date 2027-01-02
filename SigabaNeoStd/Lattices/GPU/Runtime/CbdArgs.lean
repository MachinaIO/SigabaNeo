import SigabaNeoStd.Lattices.GPU.Runtime.SampleFormat
import SigabaNeoStd.Lattices.GPU.Runtime.CursorBits
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeCbdSample

namespace SigabaNeo.Lattices.GPU.Runtime.Cbd
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5900000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
abbrev code := cbdSample_kernel.body

structure Input where
  s : Shape
  eta : ℕ
  compact : Bool
  x : ℕ → ℕ

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  eta : 0 < v.eta
  limitEta : v.eta < 2^63

structure Acc where
  cursor : Cursor
  total : ℕ

namespace Input
def words (v : Input) := (2*v.eta+63)/64
def args (v : Input) := [v.eta,v.words,v.compact.toNat]
def fmt (v : Input) : Sample.Format := ⟨v.s,v.compact,v.args,v.words,v.x⟩
abbrev call (v : Input) := v.fmt.call
def xs (v : Input) := coin v.x v.words
def rounds (v : Input) := (v.eta+63)/64
def width (v : Input) (j : ℕ) := min (v.eta-64*j) 64
def pass (v : Input) (i : ℕ) (init : Cursor) : ℕ → Acc
  | 0 => ⟨init,0⟩
  | j+1 =>
    let a := v.pass i init j
    let x := a.cursor.take (v.xs i) (v.width j)
    ⟨a.cursor.after (v.xs i) (v.width j),popCount x + a.total⟩
def positive (v : Input) (i : ℕ) := v.pass i .empty v.rounds
def negative (v : Input) (i : ℕ) := v.pass i (v.positive i).cursor v.rounds
def word (v : Input) (i : ℕ) := ((v.positive i).total+B-(v.negative i).total)%B
abbrev value (v : Input) := v.fmt.value v.word

def regs (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Bindings :=
  [(20,i),(25,v.fmt.work),(32,v.call.step),
   (7,L.paramsAddr),(8,v.s.limbs),(11,tailAddr L.paramsAddr v.s.limbs),
   (12,v.eta),(13,v.words),(24,v.s.degree),(27,inverse v.s.degree),(28,v.s.width),
   (29,L.outViewsDescAddr),(35,plus (plus L.paramsAddr (scaled v.s.limbs 3)) 80),
   (36,L.coinsAddr)]

def cycle (v : Input) (L : PtxHeapLayout 0 1) : Cycle :=
  ⟨128,265,264,197,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

theorem Valid.pos (h : Valid v) : 0 < v.fmt.work := Sample.Format.pos h.shape
theorem Valid.limit (h : Valid v) : v.fmt.work < 2^62 := Sample.Format.limit h.shape
theorem Valid.words (h : Valid v) : v.words < B := by unfold Input.words;have := h.limitEta;omega
theorem size_eq (h : Valid v) :
    low (low v.s.cols v.s.rows) v.s.degree = v.call.work :=
  Sample.Format.size_eq (p:=v.fmt) h.shape
theorem word_lt (v : Input) (i : ℕ) : v.word i < B := Nat.mod_lt _ (by decide)

theorem valid (v : Input) (L : PtxHeapLayout 0 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 14⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have coins := r.get (d.io t).tapePtr
  have p2 := r.get (d.io t).outputs
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have eta := u.fixed (j:=0) args rfl (h.limitEta.trans (by decide : 2^63 < B))
  have words := u.fixed (j:=1) args rfl h.words
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.outViewsDescAddr,.load L.coinsAddr,.load v.s.limbs,.load v.eta,
     .load v.words,.load v.s.cols,.load v.s.rows,.load v.s.degree]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 23 reads (.branch false
      (.block 10 [.load (inverse v.s.degree),.load v.s.width] (.branch true .stop)))) (d.code t) ?_
    exact path%[p0,p2,coins,1,limbs,3,eta,words,7,cols,rows,1,degree,2,enter,idg,word,8,rfl,rfl,
      rfl,ix,count,stride,kept% 11]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 265 by unfold Input.cycle;rfl]
    refine through (path:=.block 23 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p2,coins,1,limbs,3,eta,words,7,cols,rows,1,degree,2,leave,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Cbd
