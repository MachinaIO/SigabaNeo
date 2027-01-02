import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionDiscard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionOperands

/-! # Unaligned product quotient and rounding predicate -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Discard

set_option maxRecDepth 49152
set_option maxHeartbeats 8100000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {y : ℕ}

def contractWords (p : Plan) (q : ℕ) : Bindings :=
  (List.range 8).map fun i =>
    (p.mode.atSite 786 1045+min (5*i) 34,Fixed.word q i)

def residue (p : Plan) (x y k : ℕ) :=
  point (p.mode.atSite 932 1247)
    ([(p.mode.atSite 776 1036,k),(p.mode.atSite 825 1084,Discard.top y k p.residual),
      (p.mode.atSite 680 1034,0)] ++ p.contractWords (y/2^p.s.gap) ++ p.carryAlong x)

def propagate (p : Plan) (x q flag : ℕ) :=
  point (p.mode.atSite 966 1281)
    ((p.mode.atSite 825 1084,flag)::(p.contractWords q ++ p.carryAlong x))

def contracted (p : Plan) (x q : ℕ) :=
  point (p.mode.atSite 1005 1540) (p.contractWords q ++ p.carryAlong x)

theorem Valid.divide (v : p.Valid) (x : ℕ) (src : p.Holds M 0 16 y) (heap : List Alloc) :
    Through (p.prog heap) lead p.readSet blank M (p.productRead x) M
      (p.residue x y p.quotient) := by
  have hc := (p.device heap).code lead
  unfold productRead residue contractWords carryAlong
  cases e : p.mode <;> rw [e] at hc
  · refine through (path:=.block 50 [.load (Fixed.word y (p.quotient+1)),
            .load (Fixed.word y (p.quotient+0)),
            .load (Fixed.word y (p.quotient+2)),
            .load (Fixed.word y (p.quotient+3)),
            .load (Fixed.word y (p.quotient+4)),
            .load (Fixed.word y (p.quotient+5)),
            .load (Fixed.word y (p.quotient+6)),
            .load (Fixed.word y (p.quotient+7)),
            .load (Fixed.word y (p.quotient+8))] .stop) hc ?_
    exact path%[4,v.readProduct heap src 1 (by decide),v.readProduct heap src 0 (by decide),5,
      v.readProduct heap src 2 (by decide),4,v.readProduct heap src 3 (by decide),4,
      v.readProduct heap src 4 (by decide),4,v.readProduct heap src 5 (by decide),4,
      v.readProduct heap src 6 (by decide),4,v.readProduct heap src 7 (by decide),4,
      v.readProduct heap src 8 (by decide),8,rfl,rfl,rfl,rfl,rfl,
      congrArg some (v.divWord y 0 (by decide) (Discard.pair y (p.quotient+0))),
      congrArg some (v.divWord y 1 (by decide) (Discard.pair y (p.quotient+1))),
      congrArg some (v.divWord y 2 (by decide) (Discard.pair y (p.quotient+2))),
      congrArg some (v.divWord y 3 (by decide) (Discard.pair y (p.quotient+3))),
      congrArg some (v.divWord y 4 (by decide) (Discard.pair y (p.quotient+4))),
      congrArg some (v.divWord y 5 (by decide) (Discard.pair y (p.quotient+5))),
      congrArg some (v.divWord y 6 (by decide) (Discard.pair y (p.quotient+6))),
      congrArg some (v.divWord y 7 (by decide) (Discard.last y (p.quotient+7))),kept% 14]
  · refine through (path:=.block 50 [.load (Fixed.word y (p.quotient+1)),
            .load (Fixed.word y (p.quotient+0)),
            .load (Fixed.word y (p.quotient+2)),
            .load (Fixed.word y (p.quotient+3)),
            .load (Fixed.word y (p.quotient+4)),
            .load (Fixed.word y (p.quotient+5)),
            .load (Fixed.word y (p.quotient+6)),
            .load (Fixed.word y (p.quotient+7)),
            .load (Fixed.word y (p.quotient+8))] .stop) hc ?_
    exact path%[4,v.readProduct heap src 1 (by decide),v.readProduct heap src 0 (by decide),5,
      v.readProduct heap src 2 (by decide),4,v.readProduct heap src 3 (by decide),4,
      v.readProduct heap src 4 (by decide),4,v.readProduct heap src 5 (by decide),4,
      v.readProduct heap src 6 (by decide),4,v.readProduct heap src 7 (by decide),4,
      v.readProduct heap src 8 (by decide),8,rfl,rfl,rfl,rfl,rfl,
      congrArg some (v.divWord y 0 (by decide) (Discard.pair y (p.quotient+0))),
      congrArg some (v.divWord y 1 (by decide) (Discard.pair y (p.quotient+1))),
      congrArg some (v.divWord y 2 (by decide) (Discard.pair y (p.quotient+2))),
      congrArg some (v.divWord y 3 (by decide) (Discard.pair y (p.quotient+3))),
      congrArg some (v.divWord y 4 (by decide) (Discard.pair y (p.quotient+4))),
      congrArg some (v.divWord y 5 (by decide) (Discard.pair y (p.quotient+5))),
      congrArg some (v.divWord y 6 (by decide) (Discard.pair y (p.quotient+6))),
      congrArg some (v.divWord y 7 (by decide) (Discard.last y (p.quotient+7))),kept% 21]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
