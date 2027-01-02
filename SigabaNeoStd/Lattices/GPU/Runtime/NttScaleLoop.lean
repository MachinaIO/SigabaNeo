import SigabaNeoStd.Lattices.GPU.Runtime.NttState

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

/-! Only the inverse transform performs a final pass over the scaled outputs. -/

theorem scaleEnter (h : Valid v) (d : Device v.call P L code true) (inv : v.inv = true) :
    Through P t R W M (v.scaleStart L t p) M (v.scaleHead L t p t.2.val) := by
  rw [Input.scaleHead]
  have test : taken (bit (decide (v.n ≤ t.2.val) || !v.inv)) = decide (v.n ≤ t.2.val) := by
    simp only [taken_bit,inv,Bool.not_true,Bool.or_false]
  split
  · rename_i hi
    have more := congrArg some (test.trans (decide_eq_false (Nat.not_le_of_lt hi)))
    have width := isFour h.shape.width_lt
    split
    · rename_i hw
      have take := congrArg some (width.trans (decide_eq_true hw))
      refine through (path:=.branch false (.block 1 [] (.branch true (.block 1 []
        .stop)))) (d.code t) ?_
      exact path%[more,1,take,1,rfl,rfl,rfl,kept% 30]
    · rename_i hw
      have take := congrArg some (width.trans (decide_eq_false hw))
      refine through (path:=.branch false (.block 1 [] (.branch false (.branch true (.block 1 []
        .stop))))) (d.code t) ?_
      exact path%[more,1,take,rfl,1,rfl,rfl,rfl,kept% 30]
  · rename_i hi
    have take := congrArg some (test.trans (decide_eq_true (Nat.le_of_not_lt hi)))
    refine through (path:=.branch true .stop) (d.code t) ?_
    exact path%[take,rfl,rfl,kept% 30]

def scaledCell (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p i : ℕ) :=
  if v.s.width = 4 then point 617 ((419,i)::v.regs L t p)
  else point 703 ((485,i)::v.regs L t p)

theorem scaleNext (h : Valid v) (d : Device v.call P L code true) (hi : i < v.n) :
    Through P t R W M (scaledCell v L t p i) M (v.scaleHead L t p (i+256)) := by
  obtain ⟨e,cmp⟩ := incBound hi h.degree
  rw [scaledCell,Input.scaleHead]
  by_cases yes : i+256 < v.n
  · have take := congrArg some (cmp.trans (decide_eq_true yes))
    rw [ite_eq_left yes]
    split
    · refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,congrArg some e,kept% 30]
    · refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,congrArg some e,kept% 30]
  · have take := congrArg some (cmp.trans (decide_eq_false yes))
    rw [ite_eq_right yes]
    split
    · refine through (path:=.block 2 [] (.branch false (.branch true .stop))) (d.code t) ?_
      exact path%[2,take,rfl,rfl,rfl,kept% 30]
    · refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 30]


end SigabaNeo.Lattices.GPU.Runtime.Ntt
