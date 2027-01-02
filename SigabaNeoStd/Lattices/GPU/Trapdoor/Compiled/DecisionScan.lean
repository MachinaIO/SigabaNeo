import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionDivide

/-! # Examining all complete words discarded by the gap -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 49152
set_option maxHeartbeats 7900000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


theorem discarded {y : ℕ} (x : ℕ) (src : p.Holds M 0 16 y) (heap : List Alloc)
    (k : ℕ) (hk : k ≤ 2) :
    Through (p.prog heap) lead p.readSet blank M (p.residue x y k) M
      (p.propagate x (y/2^p.s.gap) (Discard.need y (32*k+p.residual))) := by
  have hc := (p.device heap).code lead
  have sp : 0+16 ≤ p.mode.frameSpace.words := by have := p.room;omega
  have get (i : ℕ) (hi : i < 16) := src.load (p.localMemory heap lead) sp
    (R:=p.readSet) (fun _ e => .inr (e.whole sp)) hi
  unfold residue propagate carryAlong contractWords
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;>
    cases e : p.mode <;> rw [e] at hc
  · refine through (path:=.block 1 [] (.branch true .stop)) hc ?_
    exact path%[1,rfl,rfl,rfl,congrArg some (Discard.zero y p.residual_lt),kept% 22]
  · refine through (path:=.block 1 [] (.branch true .stop)) hc ?_
    exact path%[1,rfl,rfl,rfl,congrArg some (Discard.zero y p.residual_lt),kept% 29]
  · refine through (path:=.block 1 [] (.branch false
          (.block 3 [] (.branch true
          (.block 1 [] (.branch false
          (.block 8 [.load (Fixed.word y 0)] (.branch false .stop)))))))) hc ?_
    exact path%[1,rfl,3,rfl,1,rfl,2,get 0 (by decide),5,rfl,rfl,rfl,congrArg some (Discard.one y p.residual_lt),kept% 22]
  · refine through (path:=.block 1 [] (.branch false
          (.block 3 [] (.branch true
          (.block 1 [] (.branch false
          (.block 8 [.load (Fixed.word y 0)] (.branch false .stop)))))))) hc ?_
    exact path%[1,rfl,3,rfl,1,rfl,2,get 0 (by decide),5,rfl,rfl,rfl,congrArg some (Discard.one y p.residual_lt),kept% 29]
  · refine through (path:=.block 1 [] (.branch false
          (.block 3 [] (.branch true
          (.block 1 [] (.branch false
          (.block 8 [.load (Fixed.word y 0)] (.branch true
          (.block 6 [.load (Fixed.word y 1)] (.branch false .stop)))))))))) hc ?_
    exact path%[1,rfl,3,rfl,1,rfl,2,get 0 (by decide),5,rfl,get 1 (by decide),5,rfl,rfl,rfl,
      congrArg some (Discard.two y p.residual_lt),kept% 22]
  · refine through (path:=.block 1 [] (.branch false
          (.block 3 [] (.branch true
          (.block 1 [] (.branch false
          (.block 8 [.load (Fixed.word y 0)] (.branch true
          (.block 6 [.load (Fixed.word y 1)] (.branch false .stop)))))))))) hc ?_
    exact path%[1,rfl,3,rfl,1,rfl,2,get 0 (by decide),5,rfl,get 1 (by decide),5,rfl,rfl,rfl,
      congrArg some (Discard.two y p.residual_lt),kept% 29]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
