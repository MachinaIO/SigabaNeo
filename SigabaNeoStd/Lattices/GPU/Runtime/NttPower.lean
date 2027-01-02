import SigabaNeoStd.Lattices.GPU.Runtime.NttIndex

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9700000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

/-! The twiddle factor is obtained by repeated squaring. The guard
for degree one is unreachable for a live butterfly. -/
variable {e : ℕ}

def powered (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p j i x : ℕ) :=
  point 321 ((139,x)::v.atPair L t p j i)
def loop (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p j i e a x : ℕ) :=
  if e = 0 then powered v L t p j i x
  else point 160 ([(136,e),(141,a),(139,x)] ++ v.atPair L t p j i)
def squared (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p j i e a x : ℕ) :=
  point 240 ([(136,e),(141,a),(139,Power.update (v.q p) e a x)] ++ v.atPair L t p j i)

theorem update (h : Valid v) (d : Device v.call P L code true) (he : 0 < e) (ha : a < B)
    (hx : x < v.q p) :
    Through P t R W M (loop v L t p j i e a x) M (squared v L t p j i e a x) := by
  have q := h.modulus p
  simp only [loop,ite_eq_right he.ne']
  by_cases z : e%2 = 0
  · have take := congrArg some ((Power.even_eq e).trans (decide_eq_true z))
    simp only [squared,Power.update,ite_eq_left z]
    refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
    exact path%[5,take,rfl,rfl,kept% 38]
  · have take := congrArg some ((Power.even_eq e).trans (decide_eq_false z))
    have val := congrArg some (Wide.product_eq (hx.trans_le q.2) ha q.1 q.2)
    simp only [squared,Power.update,ite_eq_right z]
    refine through (path:=.block 5 [] (.branch false (.block 74 [] .stop))) (d.code t) ?_
    exact path%[5,take,74,rfl,rfl,rfl,rfl,val,kept% 35]

theorem iteration (h : Valid v) (d : Device v.call P L code true) (he : 0 < e)
    (b : e < B) (ha : a < B) (hx : x < v.q p) :
    Through P t R W M (loop v L t p j i e a x) M
      (loop v L t p j i (e/2) (a*a%v.q p) (Power.update (v.q p) e a x)) := by
  refine (update h d he ha hx).chain ?_
  have q := h.modulus p
  have half : shr e 1 = e/2 := shr_eq b (by decide)
  have test := (congrArg (fun z => IntOp.taken (AluOp.apply (.setp .ne 64 true) [z,0]))
    half).trans (nonzero (by omega))
  rw [loop]
  split
  · rename_i z
    have take := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
    refine through (path:=.block 80 [] (.branch false .stop)) (d.code t) ?_
    exact path%[80,take,rfl,rfl,kept% 36]
  · rename_i z
    have take := congrArg some (test.trans (decide_eq_true z))
    have val := congrArg some (Power.square_eq ha q.1 q.2)
    refine through (path:=.block 80 [] (.branch true .stop)) (d.code t) ?_
    exact path%[80,take,rfl,rfl,congrArg some half,val,kept% 36]

theorem enter (h : Valid v) (d : Device v.call P L code true) (hi : i < v.n/2) :
    Through P t R W M (v.evaluate L t p j i) M
      (loop v L t p j i (v.exponent j i) (v.root p) 1) := by
  have b : v.exponent j i < B := (BitReverse.rev_lt h.power _).trans h.n64
  have test : IntOp.taken (either (AluOp.apply (.setp .eq 64 true) [v.n,1])
      (AluOp.apply (.setp .eq 64 true) [v.exponent j i,0])) = decide (v.exponent j i = 0) := by
    rw [eq64 h.n64 (by decide),eq64 b (by decide),either_eq,taken_bit,
      decide_eq_false (show v.n ≠ 1 by omega),Bool.false_or]
  rw [loop]
  split
  · rename_i z
    have take := congrArg some (test.trans (decide_eq_true z))
    refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
    exact path%[4,take,rfl,rfl,kept% 36]
  · rename_i z
    have take := congrArg some (test.trans (decide_eq_false z))
    refine through (path:=.block 4 [] (.branch false (.block 2 [] .stop))) (d.code t) ?_
    exact path%[4,take,2,rfl,rfl,kept% 38]

theorem twiddle (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hj : j < v.n.log2) (hi : i < v.n/2) :
    Through P t R W M (v.pairHead L t p j i) M (powered v L t p j i (v.twist p j i)) := by
  have q := h.modulus p
  have b : v.exponent j i < B := (BitReverse.rev_lt h.power _).trans h.n64
  have root : v.root p < B := Nat.mod_lt _ (by decide)
  have one : 1 < v.q p := (h.q p).1
  have run : Through P t R W M (loop v L t p j i (v.exponent j i) (v.root p) 1) M
      (powered v L t p j i (1*v.root p^v.exponent j i%v.q p)) :=
    Power.run (loop v L t p j i) (powered v L t p j i) q.1 q.2 (fun _ _ => rfl)
      (fun _ _ _ => iteration h d) b root one
  rw [one_mul] at run
  exact (locate h d hp hj hi).chain ((enter h d hi).chain run)


end SigabaNeo.Lattices.GPU.Runtime.Ntt
