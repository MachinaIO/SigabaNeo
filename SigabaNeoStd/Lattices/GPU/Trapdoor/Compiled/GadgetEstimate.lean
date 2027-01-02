import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetHint

/-! # Floating quotient and the range check before conversion -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Screen

set_option maxRecDepth 65536
set_option maxHeartbeats 8900000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


open Double Double.PTX

def estimated (b : Stage p) (pos i : ℕ) := point 379
  ([(330,b.approx),(316,b.magnitude%2^64),(317,b.magnitude/2^64),(314,b.factor),(315,b.sign),
    (273,p.extras),(272,pos)] ++ b.centerRegs i)

theorem Valid.estimate (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.enter i pos) M
      (if b.outside then b.sampled i none else b.estimated pos i) := by
  have ml : b.magnitude%2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have mh : b.magnitude/2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr b.magnitude_lt
  have dl : b.divisor%2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have dh : b.divisor/2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr h.divisor_range.2
  have f := (splitWord_eq b.magnitude_lt).1
  have d := (splitWord_eq h.divisor_range.2).1
  have n := negate f ((Span.split b.magnitude_lt).1.range (by decide) (by decide))
  obtain ⟨c,w,e⟩ := h.hint
  refine (h.centered hc pos i).chain ?_
  cases out : b.outside with
  | true =>
    refine through (path:=.block 18 [] (.branch true .stop)) hc ?_
    exact path%[⟨rfl,downCast mh⟩,⟨rfl,(with64 mh).1⟩,⟨rfl,downCast ml⟩,
      ⟨rfl,alu_defined f⟩,⟨rfl,alu_defined n⟩,1,⟨rfl,c⟩,⟨rfl,w⟩,
      ⟨rfl,downCast dh⟩,⟨rfl,(with64 dh).1⟩,⟨rfl,downCast dl⟩,⟨rfl,alu_defined d⟩,
      ⟨rfl,e⟩,5,congrArg some out,rfl,rfl,kept% 44]
  | false =>
    refine through (path:=.block 18 [] (.branch false .stop)) hc ?_
    exact path%[⟨rfl,downCast mh⟩,⟨rfl,(with64 mh).1⟩,⟨rfl,downCast ml⟩,
      ⟨rfl,alu_defined f⟩,⟨rfl,alu_defined n⟩,1,⟨rfl,c⟩,⟨rfl,w⟩,
      ⟨rfl,downCast dh⟩,⟨rfl,(with64 dh).1⟩,⟨rfl,downCast dl⟩,⟨rfl,alu_defined d⟩,
      ⟨rfl,e⟩,5,congrArg some out,rfl,rfl,kept% 52]
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
