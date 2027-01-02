import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetGuard
import SigabaNeoStd.GPU.PTX.Block.SignedProduct

/-! # Runtime weights, norm recurrence and the common loop branch -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 42000
set_option maxHeartbeats 5500000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


variable {d : Digit}

def advanced (b : Stage p) (x pos i : ℕ) :=
  let n := b.next x
  point 3490 ([(272,pos),(10,n.weight),(12,n.norm%2^64),(13,n.norm/2^64),
    (189,n.height%2^64),(192,n.height/2^64),(255,n.scale),(269,n.v),(271,b.i)] ++
    p.constantRegs b.row i)

def resume (b : Stage p) (x pos i : ℕ) :=
  if b.i+1 < p.digits then (b.next x).enter i pos
  else p.rootPoint b.row i (b.next x).height

theorem Valid.first_depth (h : b.Valid) (he : b.i ≤ p.extras) (x : ℕ) :
    (b.next x).depth = b.depth := by
  have := h.plan.count
  unfold depth
  rw [next_i]
  unfold Plan.extras at he
  omega

theorem Valid.noDrop (h : b.Valid) (le : b.i ≤ p.extras) (x : ℕ) :
    (b.next x).weight = b.weight ∧ (b.next x).norm = b.norm := by
  rw [weight,norm,h.first_depth le]
  exact ⟨rfl,rfl⟩

theorem Valid.decrease (h : b.Valid) (he : p.extras < b.i) (x : ℕ) :
    (b.next x).depth+1 = b.depth := by
  have := h.plan.count
  have := h.stage
  unfold depth
  rw [next_i]
  unfold Plan.extras at he
  omega

theorem Valid.drop (h : b.Valid) (he : p.extras < b.i) (x : ℕ) :
    b.weight/p.s.base = (b.next x).weight ∧ (b.next x).norm = b.prev := by
  unfold weight norm prev
  rw [h.decrease he]
  have r := h.plan.shape.base.1
  have pos : 0 < p.s.base := by omega
  rw [← h.decrease he x,pow_succ,Nat.mul_div_cancel _ pos]
  exact ⟨rfl,rfl⟩

theorem Valid.changes (h : b.Valid) :
    (b.i+1)%2^32 = b.i+1 ∧
      taken (bit (Cmp.gt.on 32 false p.digits ((b.i+1)%2^32))) =
        decide (b.i+1 < p.digits) := by
  have := h.plan.digits
  have := h.stage
  have le : b.i+1 < 2^32 := by omega
  refine ⟨Nat.mod_eq_of_lt le,?_⟩
  rw [taken_bit]
  simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,Nat.mod_eq_of_lt le,
    Nat.mod_eq_of_lt (show p.digits < 2^32 by omega),Int.ofNat_lt]

theorem Valid.resume (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (x pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.advanced x pos i) M (b.resume x pos i) := by
  obtain ⟨e,br⟩ := h.changes
  unfold Stage.resume
  split
  next more =>
    rw [decide_eq_true more] at br
    unfold enter cycleRegs
    rw [next_i,next_row]
    refine through (path:=.block 2 [] (.branch true .stop)) hc ?_
    exact path%[2,congrArg some br,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some e,
      kept% 31]
  next done =>
    rw [decide_eq_false done] at br
    refine through (path:=.block 2 [] (.branch false .stop)) hc ?_
    exact path%[2,congrArg some br,rfl,rfl,kept% 12]
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
