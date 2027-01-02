import SigabaNeoStd.Lattices.GPU.Runtime.MonomialModes

namespace SigabaNeo.Lattices.GPU.Runtime.Monomial
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! The accumulator and base of repeated squaring are carried in registers.
The early exit when the reduced exponent is zero performs no iterations. -/
variable {e a : ℕ}

def done (v : Input) (L : PtxHeapLayout 2 1) (i x : ℕ) :=
  point 463 ((251,x)::powers v L i)
def loop (v : Input) (L : PtxHeapLayout 2 1) (i e a x : ℕ) :=
  if e = 0 then done v L i x
  else point 302 ([(222,e),(157,a),(251,x)] ++ powers v L i)
def squared (v : Input) (L : PtxHeapLayout 2 1) (i e a x : ℕ) :=
  point 382 ([(222,e),(157,a),(251,Power.update (v.s.q i) e a x)] ++ powers v L i)

theorem update (h : Valid v) (d : Device v.call P L code) (he : 0 < e) (ha : a < B)
    (hx : x < v.s.q i) :
    Through P t R W M (loop v L i e a x) M (squared v L i e a x) := by
  have q := h.shape.q i
  simp only [loop,ite_eq_right he.ne']
  by_cases z : e%2 = 0
  · have take := congrArg some ((Power.even_eq e).trans (decide_eq_true z))
    simp only [squared,Power.update,ite_eq_left z]
    refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
    exact path%[5,take,rfl,rfl,kept% 28]
  · have take := congrArg some ((Power.even_eq e).trans (decide_eq_false z))
    have val := congrArg some (Wide.product_eq (hx.trans_le q.2) ha q.1 q.2)
    simp only [squared,Power.update,ite_eq_right z]
    refine through (path:=.block 5 [] (.branch false (.block 74 [] .stop))) (d.code t) ?_
    exact path%[5,take,74,rfl,rfl,rfl,rfl,val,kept% 25]

theorem iteration (h : Valid v) (d : Device v.call P L code) (he : 0 < e)
    (b : e < B) (ha : a < B) (hx : x < v.s.q i) :
    Through P t R W M (loop v L i e a x) M
      (loop v L i (e/2) (a*a%v.s.q i) (Power.update (v.s.q i) e a x)) := by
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
    exact path%[80,take,rfl,rfl,kept% 26]
  · rename_i z
    have take := congrArg some (test.trans (decide_eq_true z))
    have val := congrArg some (Power.square_eq ha q.1 q.2)
    refine through (path:=.block 80 [] (.branch true .stop)) (d.code t) ?_
    exact path%[80,take,rfl,rfl,congrArg some half,val,kept% 26]

theorem enter (h : Valid v) (d : Device v.call P L code) :
    Through P t R W M (evaluate v L i) M (loop v L i (v.e i) (v.root i) 1) := by
  have b : v.e i < B := (Nat.mod_lt _ h.shape.period.1).trans h.shape.period.2
  rw [loop]
  split
  · rename_i z
    have take := congrArg some ((zero64 b).trans (decide_eq_true z))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 26]
  · rename_i z
    have take := congrArg some ((zero64 b).trans (decide_eq_false z))
    refine through (path:=.block 2 [] (.branch false (.block 1 [] .stop))) (d.code t) ?_
    exact path%[2,take,1,rfl,rfl,kept% 28]

theorem eval (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (ev : v.eval = true) :
    Through P t R W M (modes v L i) M (finalValue v L i) := by
  have q := h.shape.q i
  have b : v.e i < B := (Nat.mod_lt _ h.shape.period.1).trans h.shape.period.2
  have root : v.root i < B := Nat.mod_lt _ (by decide)
  have one : 1 < v.s.q i := (h.shape.moduli _ (h.shape.limb i)).1
  have run : Through P t R W M (loop v L i (v.e i) (v.root i) 1) M
      (done v L i (1*v.root i^v.e i%v.s.q i)) :=
    Power.run (loop v L i) (done v L i) q.1 q.2 (fun _ _ => rfl)
      (fun _ _ _ => iteration h d) b root one
  rw [one_mul] at run
  refine (rootLoad h d hi r ev).chain ((enter h d).chain (run.chain ?_))
  have lim := (Nat.mod_lt (v.root i^v.e i) q.1).trans_le q.2
  have val := congrArg some ((Wide.product_eq lim (h.shape.at_lt v.x i) q.1 q.2).trans
    (show _ = v.value i by simp [Input.value,ev]))
  refine through (path:=.block 74 [] (.branch true .stop)) (d.code t) ?_
  exact path%[74,rfl,rfl,rfl,val,kept% 21]

end SigabaNeo.Lattices.GPU.Runtime.Monomial
