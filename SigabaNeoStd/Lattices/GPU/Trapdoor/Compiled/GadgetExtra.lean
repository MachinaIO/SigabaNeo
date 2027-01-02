import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStep
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttOps

/-! # Extra-digit correction and scale update for each 64-bit prime -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord

set_option maxRecDepth 70000
set_option maxHeartbeats 10800000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


variable {d : Digit}

def reduced (b : Stage p) (d : Digit) (i : ℕ) :=
  point 3397 ([(2944,bit (decide (Lachesis.toInt 64 d.value < 0))),
    (3004,b.correction d.value),(272,d.pos)] ++ b.cycleRegs i)

def correctedRegs (b : Stage p) (d : Digit) (i : ℕ) :=
  point 3416 ([(269,b.adjusted d.value),(272,d.pos),(10,b.weight),
    (12,b.norm%2^64),(13,b.norm/2^64),(189,b.height%2^64),(192,b.height/2^64),
    (255,b.scale),(271,b.i)] ++ p.constantRegs b.row i)

theorem Valid.reduceValue (h : b.Valid) (hx : x < 2^64) :
    Reciprocal.multiply (limbs p.md.mu) p.prime (Signed.absolute x) b.scale = b.correction x := by
  have hp : 0 < p.prime := (by decide : 0 < 3).trans_le h.plan.prime.1
  rw [Signed.absolute_eq hx]
  exact Reciprocal.multiply_eq (Signed.magnitude_lt hx) h.scale hp h.plan.prime.2

theorem Valid.reduce (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (hd : d.value < 2^64) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.extracted 3320 d i) M (b.reduced d i) := by
  refine through (path:=.block 77 [] .stop) hc ?_
  exact path%[77,rfl,rfl,rfl,congrArg some (h.reduceValue hd),kept% 40]

theorem Valid.correctValue (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (d : Digit) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.reduced d i) M (b.correctedRegs d i) := by
  have lt := h.correction d.value
  have hp := h.plan.prime.2
  have test := taken_bit (decide (Lachesis.toInt 64 d.value < 0))
  unfold correctedRegs Stage.adjusted
  split
  next neg =>
    have br := test.trans (decide_eq_true neg)
    have eq := Ntt.sum64_eq h.v (b.correction d.value) hp
    refine through (path:=.branch true (.block 6 [] .stop)) hc ?_
    exact path%[congrArg some br,6,rfl,rfl,congrArg some eq,kept% 39]
  next pos =>
    have br := test.trans (decide_eq_false pos)
    have eq := Subtract.subCode_word h.v (lt.trans hp) p.prime
    refine through (path:=.branch false (.block 4 [] (.branch true .stop))) hc ?_
    exact path%[congrArg some br,4,rfl,rfl,rfl,congrArg some eq,kept% 39]

theorem Valid.scaleMod (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (e : b.i < p.extras) (d : Digit) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.correctedRegs d i) M
      (b.advanced d.value d.pos i) := by
  have unchanged := h.noDrop e.le d.value
  have hp : 0 < p.prime := (by decide : 0 < 3).trans_le h.plan.prime.1
  have hb := h.plan.shape.base.2.trans (by decide : 2^32 < 2^64)
  have r := Reciprocal.multiply_eq h.scale hb hp h.plan.prime.2
  simp only [advanced,unchanged.1,unchanged.2]
  rw [next,ite_eq_left e]
  refine through (path:=.block 74 [] .stop) hc ?_
  exact path%[74,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some r,kept% 33]

theorem Valid.extra (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (e : b.i < p.extras) (hd : d.value < 2^64) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.extracted 3320 d i) M
      (b.advanced d.value d.pos i) :=
  ((h.reduce hc hd i).chain (h.correctValue hc d i)).chain (h.scaleMod hc e d i)
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
