import SigabaNeoStd.Lattices.GPU.Runtime.NttGates
import SigabaNeoStd.GPU.PTX.Block.Width

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

/-! Both division paths, including widening after a 32-bit quotient.
The 32-bit optimization is guarded by both operands fitting. -/
def spaced (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p j : ℕ) :=
  point 133 ((116,v.gap j)::v.phaseRegs L t p j)

theorem spacing (h : Valid v) (d : Device v.call P L code true) (hj : j < v.n.log2) :
    Through P t R W M (v.inPhase L t p j) M (spaced v L t p j) := by
  rw [Input.inPhase,ite_eq_left hj]
  have limit : scaled (v.m j) 1 < B := (doubled h hj).trans_lt ((h.doubled hj).trans_lt h.n64)
  have pos : 0 < scaled (v.m j) 1 := by rw [doubled h hj];have := (h.pieces hj).1;omega
  have val : v.n/scaled (v.m j) 1 = v.gap j := by rw [doubled h hj,h.divide hj]
  have test := narrow_test h.n64 limit
  by_cases small : v.n < 2^32 ∧ scaled (v.m j) 1 < 2^32
  · have take := congrArg some (test.trans (decide_eq_true small))
    have eq := congrArg some ((div32_eq small.1 small.2).trans val)
    refine through (path:=.block 4 [] (.branch true (.block 5 [] .stop))) (d.code t) ?_
    exact path%[4,take,3,exact_div32 _ pos small.2,1,rfl,rfl,eq,kept% 31]
  · have take := congrArg some (test.trans (decide_eq_false small))
    have eq := congrArg some ((quot_eq h.n64 limit).trans val)
    refine through (path:=.block 4 [] (.branch false (.block 2 [] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[4,take,1,exact_div 64 _ pos limit,rfl,rfl,rfl,eq,kept% 31]

theorem pairEnter (h : Valid v) (d : Device v.call P L code true) (hj : j < v.n.log2) :
    Through P t R W M (v.inPhase L t p j) M (v.pairHead L t p j t.2.val) := by
  refine (spacing h d hj).chain ?_
  have test := (congrArg IntOp.taken (leWord ((Nat.div_le_self v.n 2).trans_lt h.n64)
    (show t.2.val < B by have := t.2.isLt;omega))).trans (taken_bit _)
  rw [Input.pairHead];split
  · rename_i hi
    have take := congrArg some (test.trans (decide_eq_false (Nat.not_le_of_lt hi)))
    refine through (path:=.block 1 [] (.branch false (.block 1 [] .stop))) (d.code t) ?_
    exact path%[1,take,1,rfl,rfl,kept% 33]
  · rename_i hi
    have take := congrArg some (test.trans (decide_eq_true (Nat.le_of_not_lt hi)))
    refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
    exact path%[1,take,rfl,rfl,kept% 31]

def grouped (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p j i : ℕ) :=
  point 146 ((126,i/v.gap j)::v.pairRegs L t p j i)

theorem group (h : Valid v) (d : Device v.call P L code true)
    (hj : j < v.n.log2) (hi : i < v.n/2) :
    Through P t R W M (v.pairHead L t p j i) M (grouped v L t p j i) := by
  rw [Input.pairHead,ite_eq_left hi]
  have a := hi.trans_le (Nat.div_le_self ..)
  have pos := (h.split hj).pos
  have lim : v.gap j < B := by
    rw [← h.divide hj];exact (Nat.div_le_self ..).trans_lt h.n64
  have test := narrow_test (a.trans h.n64) lim
  by_cases sm : i < 2^32 ∧ v.gap j < 2^32
  · have take := congrArg some (test.trans (decide_eq_true sm))
    refine through (path:=.block 3 [] (.branch true (.block 4 [] .stop))) (d.code t) ?_
    exact path%[3,take,2,exact_div32 _ pos sm.2,1,rfl,rfl,congrArg some (div32_eq sm.1 sm.2),
      kept% 33]
  · have take := congrArg some (test.trans (decide_eq_false sm))
    refine through (path:=.block 3 [] (.branch false (.block 1 [] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[3,take,exact_div 64 _ pos lim,rfl,rfl,rfl,
      congrArg some (quot_eq (a.trans h.n64) lim),kept% 33]

namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p j i : ℕ)
def atPair : Bindings :=
  [(132,v.index p (v.pos j i false)),(133,v.index p (v.pos j i true))] ++ v.pairRegs L t p j i
def evaluate := point 153 ((136,v.exponent j i)::v.atPair L t p j i)
end Input

theorem locate (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hj : j < v.n.log2) (hi : i < v.n/2) :
    Through P t R W M (v.pairHead L t p j i) M (v.evaluate L t p j i) := by
  refine (group h d hj hi).chain ?_
  obtain ⟨left,right⟩ := h.addresses hp hj hi
  have e := h.coord hj hi
  have value : BitReverse.reverse v.n (plus (i/v.gap j) (v.m j)) = v.exponent j i := by
    rw [plus_eq,Nat.mod_eq_of_lt (e.trans h.n64),BitReverse.rev_eq h.power h.n64 e];rfl
  refine through (path:=.block 7 [] .stop) (d.code t) ?_
  exact path%[7,rfl,rfl,congrArg some value,congrArg some left,congrArg some right,kept% 33]


end SigabaNeo.Lattices.GPU.Runtime.Ntt
