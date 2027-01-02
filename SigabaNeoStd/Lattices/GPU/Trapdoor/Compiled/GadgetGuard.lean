import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetNext

/-! # Testing success and the positional digit range together -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 48000
set_option maxHeartbeats 6100000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


variable {d : Digit}

def check (v f accept : ℕ) :=
  taken (bit (Cmp.eq.on 32 true ((f &&& choose 1 0 (either v accept))%2^32) 0))
def rangeFlag (p : Plan) (x : ℕ) :=
  both (bit (Cmp.le.on 64 true x p.radius))
    (bit (Cmp.ge.on 64 true x ((2^64-p.radius)%2^64)))

private theorem stopped (v accept : ℕ) : check v 0 accept = true := by
  simp only [check,Nat.zero_and]
  rfl

private theorem checked (a b : Bool) :
    check (bit a) 1 (bit b) = (!(a || b)) := by cases a <;> cases b <;> rfl

theorem rangeFlag_eq (h : p.Valid) (x : ℕ) :
    rangeFlag p x = bit (decide (-(p.radius:ℤ) ≤ Lachesis.toInt 64 x ∧
      Lachesis.toInt 64 x ≤ p.radius)) := by
  have fit := h.radius_lt
  have positive : Lachesis.toInt 64 p.radius = p.radius := by
    unfold Lachesis.toInt;split <;> omega
  have negative : Lachesis.toInt 64 ((2^64-p.radius)%2^64) = -(p.radius:ℤ) := by
    unfold Lachesis.toInt;split <;> omega
  rw [rangeFlag,both_eq]
  simp only [Cmp.on,ite_true,Cmp.test,positive,negative]
  rw [Bool.and_comm]
  apply congrArg bit;rw [Bool.eq_iff_iff];simp

theorem Valid.check_eq (h : b.Valid) (x : ℕ) :
    check b.onLeft 1 (rangeFlag p x) = decide (¬b.allowed x) := by
  rw [rangeFlag_eq h.plan,onLeft,checked,decide_not]
  congr 1

def extracted (b : Stage p) (pc : ℕ) (d : Digit) (i : ℕ) :=
  point pc ([(334,d.value),(272,d.pos)] ++ b.prevRegs i)

def route (b : Stage p) :=
  if p.extras < b.i then 3259 else if b.i = p.extras then 3295 else 3312

theorem missing (b : Stage p) (hc : Screen.At .gadget (p.prog heap) u) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.sampled i none) M
      (p.returnPoint b.row i 0 1) := by
  refine through (path:=.block 7 [] (.branch true .stop)) hc ?_
  exact path%[7,congrArg some (stopped b.onLeft (rangeFlag p 0)),rfl,rfl,kept% 10]

theorem Valid.rejected (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (bad : ¬b.allowed d.value) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.sampled i (some d)) M
      (p.returnPoint b.row i 0 1) := by
  have test := (h.check_eq d.value).trans (decide_eq_true bad)
  refine through (path:=.block 7 [] (.branch true .stop)) hc ?_
  exact path%[7,congrArg some test,rfl,rfl,kept% 10]

theorem Valid.extracted (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (ok : b.allowed d.value) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.sampled i (some d)) M
      (b.extracted b.route d i) := by
  have test := (h.check_eq d.value).trans (decide_eq_false (not_not.mpr ok))
  have late : taken (bit (Cmp.gt.on 32 false b.i (extraCount p))) =
      decide (p.extras < b.i) := by rw [extraCount_eq h.plan,h.above,Stage.above,taken_bit]
  have lift : taken (bit (Cmp.eq.on 32 true b.i (extraCount p))) =
      decide (b.i = p.extras) := by rw [extraCount_eq h.plan,h.equal,Stage.equal,taken_bit]
  unfold route
  split
  next e =>
    rw [decide_eq_true e] at late
    refine through (path:=.block 7 [] (.branch false
      (.block 2 [] (.branch true .stop)))) hc ?_
    exact path%[7,congrArg some test,2,congrArg some late,rfl,rfl,kept% 44]
  next e =>
    rw [decide_eq_false e] at late
    split
    next u =>
      rw [decide_eq_true u] at lift
      refine through (path:=.block 7 [] (.branch false (.block 2 [] (.branch false
        (.branch true (.block 2 [] (.branch true .stop))))))) hc ?_
      exact path%[7,congrArg some test,2,congrArg some late,rfl,2,congrArg some lift,
        rfl,rfl,kept% 44]
    next u =>
      rw [decide_eq_false u] at lift
      refine through (path:=.block 7 [] (.branch false (.block 2 [] (.branch false
        (.branch true (.block 2 [] (.branch false (.branch true .stop)))))))) hc ?_
      exact path%[7,congrArg some test,2,congrArg some late,rfl,2,congrArg some lift,
        rfl,rfl,rfl,kept% 44]
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
