import PE.ExpLUT.Practical.FastWords.Units
import PE.ExpLUT.Practical.FastWords.Complex

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open BlockSampler BlockSampler.IntegerTable
variable {A : Parameters} {x s : Q}

theorem Good.high {z : ℤ} (h : Good x z) : x.mag.hi.val = z.natAbs / R := by
  have hh := x.mag.lo.isLt
  rw [← h.mag,FixedPoint.Limbs.Pair.val]
  unfold R FixedPoint.Limbs.radix at *
  omega

theorem NatRep.high (h : NatRep x n) : x.mag.hi.val = n / R := by
  simpa only [Int.natAbs_natCast] using Good.high h

def floorWord (x : Q) : ℤ :=
  if x.neg then -↑x.mag.hi.val - (if x.mag.lo.val ≠ 0 then 1 else 0) else ↑x.mag.hi.val

theorem floor_word {z : ℤ} (h : Good x z) : floorWord x = z / R := by
  have he := h.val
  have hl := x.mag.lo.isLt
  rw [Q.val,FixedPoint.Limbs.signed,FixedPoint.Limbs.Pair.val] at he
  unfold floorWord
  unfold R FixedPoint.Limbs.radix at *
  split at he <;> rename_i h' <;> simp [h']
  · split <;> omega
  · omega

def guards (x s : Q) : Prop :=
  ¬x.bad ∧ x.mag.hi.val < 2^60 ∧ s.positive ∧ 0 < s.mag.hi.val ∧ s.mag.hi.val < 2^54

structure SafeTable (x s : Q) (A : Parameters) : Prop where
  center : Good x A.center
  width : NatRep s A.sigma
  low : R ≤ A.sigma
  high : A.sigma < 2^54*R
  bound : A.center.natAbs < 2^124
  valid : Valid A

theorem SafeTable.guards_ok (h : SafeTable x s A) : guards x s := by
  have hb := h.bound
  have hl := h.low
  have hh := h.high
  have hp : 0 < A.sigma := lt_of_lt_of_le (by decide) hl
  refine ⟨h.center.clean,?_,h.width.pos hp,?_,?_⟩
  · rw [h.center.high];unfold R FixedPoint.Limbs.radix;omega
  all_goals rw [h.width.high]; unfold R FixedPoint.Limbs.radix at *;omega

def sideDelta (x : Q) (right : Bool) :=
  let left := x.minus (Q.int (floorWord x))
  if right then q1.minus left else left

def residue (z : ℤ) : ℕ := (z % R).toNat
def gap (z : ℤ) (right : Bool) := if right then R - residue z else residue z

theorem residue_lt (z : ℤ) : residue z < R := by
  unfold residue R FixedPoint.Limbs.radix
  omega

theorem gap_le (z : ℤ) (r : Bool) : gap z r ≤ R := by
  unfold gap
  split
  · exact Nat.sub_le _ _
  exact (residue_lt _).le

theorem SafeTable.base (h : SafeTable x s A) : (floorWord x).natAbs ≤ 2^60 := by
  rw [floor_word h.center]
  have := h.bound
  unfold R FixedPoint.Limbs.radix
  omega

theorem SafeTable.delta (h : SafeTable x s A) (r : Bool) :
    NatRep (sideDelta x r) (gap A.center r) := by
  have e : A.center - floorWord x * rawOne = ↑(residue A.center) := by
    rw [floor_word h.center,residue]
    unfold R FixedPoint.Limbs.radix rawOne
    omega
  have hl : NatRep (x.minus (Q.int (floorWord x))) (residue A.center) := by
    rw [NatRep,← e]
    apply h.center.minus (int_good (h.base.trans_lt (by decide)))
    rw [e];exact NatRep.fit ((residue_lt _).trans (by decide))
  cases r with
  | false => exact hl
  | true =>
    have hr : Good q1 rawOne := by
      simpa only [one_mul,q1] using int_good (a := 1) (by decide)
    have ht := residue_lt A.center
    have he : (↑(R-residue A.center):ℤ) = rawOne - residue A.center := by
      rw [Nat.cast_sub ht.le];rfl
    change Good _ (↑(R-residue A.center):ℤ)
    rw [he]
    exact hr.minus hl (by rw [← he];exact NatRep.fit ((Nat.sub_le _ _).trans_lt (by decide)))

theorem SafeTable.inv (h : SafeTable x s A) : NatRep (q1.over s) (R^2 / A.sigma) := by
  have hr : NatRep q1 R := by
    rw [NatRep,show (↑R:ℤ) = rawOne by decide]
    simpa only [one_mul,q1] using int_good (a := 1) (by decide)
  rw [pow_two]
  refine hr.over h.width (lt_of_lt_of_le (by decide) h.low) ?_
  have h₁ : R*R/A.sigma ≤ R*R/R := Nat.div_le_div_left h.low (by decide)
  rw [Nat.mul_div_cancel _ (by decide)] at h₁
  exact h₁.trans_lt (by decide)

def distance (x s : Q) (right : Bool) (off : ℕ) :=
  ((sideDelta x right).plus (Q.int off)).times (q1.over s)

def ticks (A : Parameters) (right : Bool) (off : ℕ) :=
  (gap A.center right + off*R)*(R^2/A.sigma)/R

theorem SafeTable.distance_ok (h : SafeTable x s A) (r : Bool) {o : ℕ} (ho : o < 2^60) :
    NatRep (distance x s r o) (ticks A r o) := by
  have hi : gap A.center r + o*R < limit := by
    have := gap_le A.center r
    unfold limit R FixedPoint.Limbs.radix at *
    omega
  refine ((h.delta r).plus (raw_pos (ho.trans (by decide))) hi).times h.inv ?_
  have hr : R^2/A.sigma ≤ R^2/R := Nat.div_le_div_left h.low (by decide)
  rw [pow_two,Nat.mul_div_cancel _ (by decide)] at hr
  exact (Nat.div_le_of_le_mul (by rw [mul_comm R];exact Nat.mul_le_mul_left _ hr)).trans_lt hi

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
