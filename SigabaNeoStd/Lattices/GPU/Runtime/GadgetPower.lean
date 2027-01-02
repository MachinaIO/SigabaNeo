import SigabaNeoStd.Lattices.GPU.Runtime.GadgetGate

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Gadget} {P : Machine (v.call (.gadget f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.gadget f)).Id} {i k j b x : ℕ}

/-! PTX registers of the gadget exponentiation loop. -/
variable {e a : ℕ}
def done (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) (i x : ℕ) :=
  point 302 ([(113,x),(112,L.outAddrs 0)] ++ f.regs v L i)
def powers (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  [(120,v.s.q i%B),(126,(Wide.mu (v.s.q i)).1),(128,(Wide.mu (v.s.q i)).2),
   (112,L.outAddrs 0)] ++ f.regs v L i
def loop (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) (i e a x : ℕ) :=
  if e = 0 then f.done v L i x
  else point 141 ([(117,e),(132,a),(113,x)] ++ f.powers v L i)
def squared (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) (i e a x : ℕ) :=
  point 221 ([(117,e),(132,a),(113,Power.update (v.s.q i) e a x)] ++ f.powers v L i)

theorem update (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (he : 0 < e) (ha : a < B)
    (hx : x < v.s.q i) :
    Through P t R W M (f.loop v L i e a x) M (f.squared v L i e a x) := by
  have q := h.shape.q i
  simp only [loop,ite_eq_right he.ne']
  by_cases z : e%2 = 0
  · have take := congrArg some ((Power.even_eq e).trans (decide_eq_true z))
    simp only [squared,Power.update,ite_eq_left z]
    refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
    exact path%[5,take,rfl,rfl,kept% 27]
  · have take := congrArg some ((Power.even_eq e).trans (decide_eq_false z))
    have val := congrArg some (Wide.product_eq (hx.trans_le q.2) ha q.1 q.2)
    simp only [squared,Power.update,ite_eq_right z]
    refine through (path:=.block 5 [] (.branch false (.block 74 [] .stop))) (d.code t) ?_
    exact path%[5,take,74,rfl,rfl,rfl,rfl,val,kept% 24]

theorem iteration (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (he : 0 < e)
    (b : e < B) (ha : a < B) (hx : x < v.s.q i) :
    Through P t R W M (f.loop v L i e a x) M
      (f.loop v L i (e/2) (a*a%v.s.q i) (Power.update (v.s.q i) e a x)) := by
  refine (update h d he ha hx).chain ?_
  have q := h.shape.q i
  have half : shr e 1 = e/2 := shr_eq b (by decide)
  have test := (congrArg (fun z => IntOp.taken (AluOp.apply (.setp .ne 64 true) [z,0]))
    half).trans (nonzero (by omega))
  rw [loop]
  split
  · rename_i z
    have take := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
    refine through (path:=.block 80 [] (.branch false .stop)) (d.code t) ?_
    exact path%[80,take,rfl,rfl,kept% 22]
  · rename_i z
    have take := congrArg some (test.trans (decide_eq_true z))
    have val := congrArg some (Power.square_eq ha q.1 q.2)
    refine through (path:=.block 80 [] (.branch true .stop)) (d.code t) ?_
    exact path%[80,take,rfl,rfl,congrArg some half,val,kept% 25]


end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
