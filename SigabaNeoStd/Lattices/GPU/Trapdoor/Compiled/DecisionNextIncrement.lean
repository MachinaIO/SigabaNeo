import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionScan
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCarry

/-! # Refinement pass through the contraction carry chain -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 65536
set_option maxHeartbeats 14500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


theorem nextIncrement (p : Plan) (heap : List Alloc) (M : Mem) (x q : ℕ) (a : p.mode = .refill) :
    Through (p.prog heap) lead p.readSet blank M (p.propagate x q 1) M (p.contracted x (q+1)) := by
  have hc := (p.device heap).code lead
  rw [a] at hc
  unfold propagate contracted contractWords carryAlong
  rw [a]
  have h0 : Round.Full q 0 := fun _ j => (Nat.not_lt_zero _ j).elim
  by_cases e0 : Fixed.word q 0 = 2^32-1
  case neg =>
    refine through (path:=.block 1 [] (.branch false
            (.block 2 [] (.branch true .stop)))) hc ?_
    exact path%[1,rfl,2,congrArg some (Round.stop e0),rfl,rfl,congrArg some ((Round.word_succ_full h0).symm),
        congrArg some ((Round.word_succ_stop (by decide : 0 < 1) e0).symm),
        congrArg some ((Round.word_succ_stop (by decide : 0 < 2) e0).symm),
        congrArg some ((Round.word_succ_stop (by decide : 0 < 3) e0).symm),
        congrArg some ((Round.word_succ_stop (by decide : 0 < 4) e0).symm),
        congrArg some ((Round.word_succ_stop (by decide : 0 < 5) e0).symm),
        congrArg some ((Round.word_succ_stop (by decide : 0 < 6) e0).symm),
        congrArg some ((Round.word_succ_stop (by decide : 0 < 7) e0).symm),kept% 21]
  have h1 : Round.Full q 1 := h0.step e0
  by_cases e1 : Fixed.word q 1 = 2^32-1
  case neg =>
    refine through (path:=.block 1 [] (.branch false
            (.block 2 [] (.branch false
            (.block 3 [] (.branch true .stop)))))) hc ?_
    exact path%[1,rfl,2,congrArg some (Round.send e0),3,congrArg some (Round.stop e1),rfl,rfl,
        congrArg some (Round.cleared h0 e0),congrArg some ((Round.word_succ_full h1).symm),
        congrArg some ((Round.word_succ_stop (by decide : 1 < 2) e1).symm),
        congrArg some ((Round.word_succ_stop (by decide : 1 < 3) e1).symm),
        congrArg some ((Round.word_succ_stop (by decide : 1 < 4) e1).symm),
        congrArg some ((Round.word_succ_stop (by decide : 1 < 5) e1).symm),
        congrArg some ((Round.word_succ_stop (by decide : 1 < 6) e1).symm),
        congrArg some ((Round.word_succ_stop (by decide : 1 < 7) e1).symm),kept% 21]
  have h2 : Round.Full q 2 := h1.step e1
  by_cases e2 : Fixed.word q 2 = 2^32-1
  case neg =>
    refine through (path:=.block 1 [] (.branch false
            (.block 2 [] (.branch false
            (.block 3 [] (.branch false
            (.block 4 [] (.branch true .stop)))))))) hc ?_
    exact path%[1,rfl,2,congrArg some (Round.send e0),3,congrArg some (Round.send e1),4,congrArg some (Round.stop e2),rfl,
        rfl,congrArg some (Round.cleared h0 e0),congrArg some (Round.cleared h1 e1),
        congrArg some ((Round.word_succ_full h2).symm),
        congrArg some ((Round.word_succ_stop (by decide : 2 < 3) e2).symm),
        congrArg some ((Round.word_succ_stop (by decide : 2 < 4) e2).symm),
        congrArg some ((Round.word_succ_stop (by decide : 2 < 5) e2).symm),
        congrArg some ((Round.word_succ_stop (by decide : 2 < 6) e2).symm),
        congrArg some ((Round.word_succ_stop (by decide : 2 < 7) e2).symm),kept% 21]
  have h3 : Round.Full q 3 := h2.step e2
  by_cases e3 : Fixed.word q 3 = 2^32-1
  case neg =>
    refine through (path:=.block 1 [] (.branch false
            (.block 2 [] (.branch false
            (.block 3 [] (.branch false
            (.block 4 [] (.branch false
            (.block 4 [] (.branch true .stop)))))))))) hc ?_
    exact path%[1,rfl,2,congrArg some (Round.send e0),3,congrArg some (Round.send e1),4,congrArg some (Round.send e2),4,
        congrArg some (Round.stop e3),rfl,rfl,congrArg some (Round.cleared h0 e0),
        congrArg some (Round.cleared h1 e1),congrArg some (Round.cleared h2 e2),
        congrArg some ((Round.word_succ_full h3).symm),
        congrArg some ((Round.word_succ_stop (by decide : 3 < 4) e3).symm),
        congrArg some ((Round.word_succ_stop (by decide : 3 < 5) e3).symm),
        congrArg some ((Round.word_succ_stop (by decide : 3 < 6) e3).symm),
        congrArg some ((Round.word_succ_stop (by decide : 3 < 7) e3).symm),kept% 21]
  have h4 : Round.Full q 4 := h3.step e3
  by_cases e4 : Fixed.word q 4 = 2^32-1
  case neg =>
    refine through (path:=.block 1 [] (.branch false
            (.block 2 [] (.branch false
            (.block 3 [] (.branch false
            (.block 4 [] (.branch false
            (.block 4 [] (.branch false
            (.block 5 [] (.branch true .stop)))))))))))) hc ?_
    exact path%[1,rfl,2,congrArg some (Round.send e0),3,congrArg some (Round.send e1),4,congrArg some (Round.send e2),4,
        congrArg some (Round.send e3),5,congrArg some (Round.stop e4),rfl,rfl,congrArg some (Round.cleared h0 e0),
        congrArg some (Round.cleared h1 e1),congrArg some (Round.cleared h2 e2),
        congrArg some (Round.cleared h3 e3),congrArg some ((Round.word_succ_full h4).symm),
        congrArg some ((Round.word_succ_stop (by decide : 4 < 5) e4).symm),
        congrArg some ((Round.word_succ_stop (by decide : 4 < 6) e4).symm),
        congrArg some ((Round.word_succ_stop (by decide : 4 < 7) e4).symm),kept% 21]
  have h5 : Round.Full q 5 := h4.step e4
  by_cases e5 : Fixed.word q 5 = 2^32-1
  case neg =>
    refine through (path:=.block 1 [] (.branch false
            (.block 2 [] (.branch false
            (.block 3 [] (.branch false
            (.block 4 [] (.branch false
            (.block 4 [] (.branch false
            (.block 5 [] (.branch false
            (.block 5 [] (.branch true .stop)))))))))))))) hc ?_
    exact path%[1,rfl,2,congrArg some (Round.send e0),3,congrArg some (Round.send e1),4,congrArg some (Round.send e2),4,
        congrArg some (Round.send e3),5,congrArg some (Round.send e4),5,congrArg some (Round.stop e5),rfl,rfl,
        congrArg some (Round.cleared h0 e0),congrArg some (Round.cleared h1 e1),
        congrArg some (Round.cleared h2 e2),congrArg some (Round.cleared h3 e3),
        congrArg some (Round.cleared h4 e4),congrArg some ((Round.word_succ_full h5).symm),
        congrArg some ((Round.word_succ_stop (by decide : 5 < 6) e5).symm),
        congrArg some ((Round.word_succ_stop (by decide : 5 < 7) e5).symm),kept% 21]
  have h6 : Round.Full q 6 := h5.step e5
  refine through (path:=.block 1 [] (.branch false
          (.block 2 [] (.branch false
          (.block 3 [] (.branch false
          (.block 4 [] (.branch false
          (.block 4 [] (.branch false
          (.block 5 [] (.branch false
          (.block 5 [] (.branch false
          (.block 8 [] (.branch true .stop)))))))))))))))) hc ?_
  exact path%[1,rfl,2,congrArg some (Round.send e0),3,congrArg some (Round.send e1),4,congrArg some (Round.send e2),4,
      congrArg some (Round.send e3),5,congrArg some (Round.send e4),5,congrArg some (Round.send e5),8,rfl,rfl,
      rfl,congrArg some (Round.cleared h0 e0),congrArg some (Round.cleared h1 e1),
      congrArg some (Round.cleared h2 e2),congrArg some (Round.cleared h3 e3),
      congrArg some (Round.cleared h4 e4),congrArg some (Round.cleared h5 e5),
      congrArg some ((Round.word_succ_full h6).symm),congrArg some (Round.last_eq h6),kept% 21]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
