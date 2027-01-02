import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionMagnitude

/-! # Recovering the previous norm and choosing the stage center -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord

set_option maxRecDepth 65536
set_option maxHeartbeats 7100000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def extraCount (p : Plan) := AluOp.apply (.sub 32) [p.digits,p.length]

theorem extraCount_eq (h : p.Valid) : extraCount p = p.extras := by
  have := h.digits
  have := h.count
  rw [extraCount,wrap_sub _ _ (by omega),Plan.extras]
  omega

def inverted (b : Stage p) := (2^128-b.v)%2^128

def inputs (b : Stage p) (pos i : ℕ) := point 331
  ([(273,p.extras),(276,b.prev%2^64),(280,b.prev/2^64),(284,b.inverted%2^64),
    (288,b.inverted/2^64),(272,pos)] ++ b.cycleRegs i)

def equal (b : Stage p) := bit (decide (b.i = p.extras))
def lower (b : Stage p) := bit (decide (b.i < p.extras))
def onLeft (b : Stage p) := bit (decide (b.i ≤ p.extras))
def above (b : Stage p) := bit (decide (p.extras < b.i))

def selected (b : Stage p) (pos i : ℕ) := point 337
  ([(296,b.numerator%2^64),(297,b.numerator/2^64),(292,b.equal),(295,b.lower),
    (273,p.extras),(276,b.prev%2^64),(280,b.prev/2^64),(272,pos)] ++ b.cycleRegs i)

theorem Valid.previous (h : b.Valid) :
    diff (limbs b.norm) (mul b.weight b.weight) = limbs b.prev := by
  rw [mul_eq h.weight_lt h.weight_lt,diff_eq h.norm_range.2
    (by rw [norm_step];omega),norm_step,Nat.add_sub_cancel]

theorem Valid.invert (h : b.Valid) : diff (0,0) (b.v,0) = limbs b.inverted := by
  have e : limbs b.v = (b.v,0) := Prod.ext (Nat.mod_eq_of_lt h.v)
    (Nat.div_eq_of_lt h.v)
  rw [← e]
  exact diff_wrap (x:=0) (y:=b.v) (by decide) (h.v.trans (by decide))

theorem Valid.splitNorm (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.enter i pos) M (b.inputs pos i) := by
  refine through (path:=.block 27 [] .stop) hc ?_
  exact path%[27,rfl,rfl,congrArg some (extraCount_eq h.plan),
    congrArg some (congrArg Prod.fst h.previous),congrArg some (congrArg Prod.snd h.previous),
    congrArg some (congrArg Prod.fst h.invert),congrArg some (congrArg Prod.snd h.invert),kept% 40]

theorem Valid.bounds (h : b.Valid) : b.i < 2^32 ∧ p.extras < 2^32 := by
  have := h.stage
  have := h.plan.digits
  unfold Plan.extras
  omega

theorem Valid.equal (h : b.Valid) :
    bit (Cmp.eq.on 32 true b.i p.extras) = b.equal :=
  congrArg bit (Bool.eq_iff_iff.mpr ((signed32 h.bounds.1 h.bounds.2).trans
    decide_eq_true_iff.symm))

theorem Valid.left (h : b.Valid) :
    bit (Cmp.le.on 32 false b.i p.extras) = b.onLeft := by
  simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,Nat.mod_eq_of_lt h.bounds.1,
    Nat.mod_eq_of_lt h.bounds.2,Int.ofNat_le,onLeft]

theorem Valid.above (h : b.Valid) :
    bit (Cmp.gt.on 32 false b.i p.extras) = b.above := by
  simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,Nat.mod_eq_of_lt h.bounds.1,
    Nat.mod_eq_of_lt h.bounds.2,Int.ofNat_lt,Stage.above]

theorem Valid.selectN (h : b.Valid) (f : ℕ → ℕ) (z : f 0 = 0) :
    choose 0 (choose (f b.inverted) (f b.height) (bit (Cmp.eq.on 32 true b.i p.extras)))
      (ltU 32 b.i p.extras) = f b.numerator := by
  rw [h.equal,ltU_eq h.bounds.1 h.bounds.2]
  simp only [Stage.equal,choose_eq,decide_eq_true_eq,numerator,inverted]
  split_ifs <;> simp [z]

theorem Valid.select (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.inputs pos i) M (b.selected pos i) := by
  refine through (path:=.block 6 [] .stop) hc ?_
  exact path%[6,rfl,rfl,congrArg some (h.selectN (· % 2^64) rfl),
    congrArg some (h.selectN (· / 2^64) rfl),congrArg some h.equal,
    congrArg some (ltU_eq h.bounds.1 h.bounds.2),kept% 43]

def center (b : Stage p) := Lachesis.toInt 128 b.numerator
def sign (b : Stage p) := bit (decide (b.center < 0))
def magnitude (b : Stage p) := b.center.natAbs

def floating (b : Stage p) (pos i : ℕ) := point 360
  ([(316,b.magnitude%2^64),(317,b.magnitude/2^64),(314,b.factor),(315,b.sign),
    (273,p.extras),(272,pos)] ++ b.centerRegs i)

theorem signed (b : Stage p) : Sum.Decide.Term.Signed b.center := by
  unfold Sum.Decide.Term.Signed center Lachesis.toInt
  split <;> omega

theorem magnitude_lt (b : Stage p) : b.magnitude < 2^128 := by
  have := b.signed.small
  unfold magnitude
  exact_mod_cast (show (b.center.natAbs:ℤ) < 2^128 by simpa using this)

theorem sign_lo (b : Stage p) : b.numerator%2^64 = Sum.lo b.center := by
  unfold center Lachesis.toInt Sum.lo;split <;> omega

theorem Valid.sign_hi (h : b.Valid) : b.numerator/2^64 = Sum.hi b.center := by
  have := h.numerator_lt
  unfold center Lachesis.toInt Sum.hi;split <;> omega

theorem neg_eq (b : Stage p) : bit (Cmp.lt.on 64 true (Sum.hi b.center) 0) = b.sign := by
  have s := b.signed
  unfold Sum.Decide.Term.Signed at s
  simp only [sign,Cmp.on,ite_true,Cmp.test]
  apply congrArg bit
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  unfold Sum.hi Lachesis.toInt
  split_ifs <;> omega

theorem magnitude_lo (b : Stage p) :
    Sum.Decide.Term.magnitude b.center (Sum.Decide.Term.bottom b.center) =
      b.magnitude%2^64 := by
  rw [Sum.Decide.Term.magnitude_lo b.signed]
  rw [show |b.center| = (b.center.natAbs:ℤ) by simp]
  unfold Sum.lo magnitude
  omega

theorem magnitude_hi (b : Stage p) :
    Sum.Decide.Term.magnitude b.center (Sum.Decide.Term.top b.center) =
      b.magnitude/2^64 := by
  have := b.magnitude_lt
  rw [Sum.Decide.Term.magnitude_hi b.signed]
  rw [show |b.center| = (b.center.natAbs:ℤ) by simp]
  unfold Sum.hi magnitude at *
  omega

theorem Valid.divisorLow (h : b.Valid) :
    choose 1 (choose p.prime (b.norm%2^64) b.equal) b.lower = b.divisor%2^64 := by
  have := h.plan.prime
  simp only [Stage.equal,lower,choose_eq,decide_eq_true_eq,divisor]
  split_ifs <;> omega

theorem Valid.divisorHigh (h : b.Valid) :
    choose 0 (b.norm/2^64) (bit (Cmp.le.on 32 false b.i p.extras)) = b.divisor/2^64 := by
  have := h.plan.prime
  rw [h.left]
  simp only [onLeft,choose_eq,decide_eq_true_eq,divisor]
  split_ifs <;> omega

theorem Valid.factor_eq (h : b.Valid) :
    choose b.weight 1 (bit (Cmp.gt.on 32 false b.i p.extras)) = b.factor := by
  rw [h.above]
  simp only [Stage.above,choose_eq,decide_eq_true_eq,factor]

theorem half_eq (b : Stage p) :
    choose (p.s.g/2) (choose (p.s.liftHalf p.md) p.s.digitHalf b.equal) b.lower =
      b.half := by
  simp only [equal,lower,choose_eq,decide_eq_true_eq,half]

theorem Valid.centered (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.enter i pos) M (b.floating pos i) := by
  refine ((h.splitNorm hc pos i).chain (h.select hc pos i)).chain ?_
  unfold selected
  rw [b.sign_lo,h.sign_hi]
  refine through (path:=.block 23 [] .stop) hc ?_
  exact path%[23,rfl,rfl,congrArg some b.magnitude_lo,congrArg some b.magnitude_hi,
    congrArg some h.factor_eq,congrArg some b.neg_eq,rfl,rfl,congrArg some h.divisorHigh,
    congrArg some h.divisorLow,congrArg some b.half_eq,rfl,rfl,congrArg some h.left,kept% 39]
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
