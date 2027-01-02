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

theorem doubled (h : Valid v) (hj : j < v.n.log2) :
    scaled (v.m j) 1 = 2*v.m j := by
  rw [scaled_eq (by decide),pow_one,mul_comm,Nat.mod_eq_of_lt ((h.doubled hj).trans_lt h.n64)]

theorem firstGate (d : Device v.call P L code true) :
    Through P t R W M (v.resumeAt L t p 0) M (v.inPhase L t p 0) := by
  rw [Input.inPhase]
  have test := taken_bit (!decide (0 < v.n.log2))
  split
  · rename_i hi
    have take := congrArg some (test.trans (show _ = false by simp [hi]))
    refine through (path:=.branch false (.block 1 [] .stop)) (d.code t) ?_
    exact path%[take,1,rfl,rfl,kept% 31]
  · rename_i hi
    have take := congrArg some (test.trans (show _ = true by simp [hi]))
    refine through (path:=.branch true .stop) (d.code t) ?_
    exact path%[take,rfl,rfl,kept% 30]

theorem resumeGate (h : Valid v) (d : Device v.call P L code true) (hj : j ≤ v.n.log2) :
    Through P t R W M (v.resumeAt L t p j) M (v.inPhase L t p j) := by
  cases j with
  | zero => exact firstGate d
  | succ j =>
    have next : IntOp.choose (shr (v.m j) 1) (2*v.m j) (bit v.inv) = v.m (j+1) := by
      rw [choose_eq,shr_eq (h.m_lt (Nat.le_of_succ_le hj)) (by decide),pow_one,v.next]
    have test := (congrArg (fun x => taken (continuing x v.n)) next).trans
      ((congrArg IntOp.taken (continuing_eq h hj)).trans (taken_bit _))
    rw [Input.inPhase]
    split
    · rename_i yes
      have take := congrArg some (test.trans (decide_eq_true yes))
      refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,congrArg some next,kept% 30]
    · rename_i no
      have take := congrArg some (test.trans (decide_eq_false no))
      refine through (path:=.block 5 [] (.branch false .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,kept% 30]

theorem arriveGate (h : Valid v) (d : Device v.call P L code true) (hj : j < v.n.log2) :
    Through P t R W M (v.pairEnd L t p j) M (v.gate L t p (j+1)) := by
  refine through (path:=.block 1 [] .stop) (d.code t) ?_
  exact path%[1,rfl,rfl,congrArg some (doubled h hj),kept% 31]

theorem pairNext (h : Valid v) (d : Device v.call P L code true) (hi : i < v.n/2) :
    Through P t R W M (point 520 (v.pairRegs L t p j i)) M (v.pairHead L t p j (i+256)) := by
  have := h.degree
  obtain ⟨e,cmp⟩ := incBound hi (by omega)
  rw [Input.pairHead]
  split
  · rename_i yes
    have take := congrArg some (cmp.trans (decide_eq_true yes))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,congrArg some e,kept% 32]
  · rename_i no
    have take := congrArg some (cmp.trans (decide_eq_false no))
    refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 31]


end SigabaNeo.Lattices.GPU.Runtime.Ntt
