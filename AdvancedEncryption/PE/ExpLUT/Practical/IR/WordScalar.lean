import PE.ExpLUT.Practical.IR.FactorResult
import PE.ExpLUT.Practical.IR.Factor

/-! Signed two-limb semantics for the PEIR scalar scheduler. Sticky failure is propagated through each unbounded integer operation. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

abbrev radixQ := _root_.ExpLUT.LDL.radix

/-- An error masks the number. With a clear flag the signed magnitude
must represent the unbounded integer exactly, including signed zero. -/
def Scalar (x : Q) (a : ℤ) := x.bad = false → x.num = a

variable {x y : Q} {a b : ℤ}

theorem raw_exact {z : ℕ} (h : z < radixQ*radixQ) (s b : Bool) :
    (Q.raw z s b).abs = z := by
  have e := (Nat.div_lt_iff_lt_mul (show 0 < radixQ by decide)).mpr h
  simp only [Q.abs,Q.raw,Nat.mod_eq_of_lt e,Nat.mul_comm (z/radixQ)]
  exact Nat.div_add_mod _ _

theorem raw_le (z : Q) : z.abs < radixQ * radixQ := by
  have t := Nat.mul_le_mul_right radixQ z.h.isLt
  unfold Q.abs
  rw [Nat.succ_mul] at t
  exact (Nat.add_lt_add_left z.l.isLt _).trans_le t

theorem checked_value {s : Bool} (h : (checked a s).bad = false) :
    s = false ∧ a.natAbs < radixQ*radixQ ∧ (checked a s).num = a := by
  have b : s = false ∧ a.natAbs < radixQ*radixQ := by simpa [checked,Q.raw] using h
  refine ⟨b.1,b.2,?_⟩
  rw [Q.num,checked,raw_exact b.2]
  simp only [Q.raw,Nat.mod_eq_of_lt b.2,decide_eq_true_eq]
  split <;> omega

theorem zero_scalar : Scalar zero 0 := by intro; rfl
theorem self (x : Q) : Scalar x x.num := fun _ => rfl

theorem Scalar.neg (hx : Scalar x a) : Scalar x.negate (-a) := by
  intro h
  rw [← hx h]
  change (if (!x.neg && decide (x.abs ≠ 0)) then -(x.abs : ℤ) else x.abs) =
    -(if x.neg then -(x.abs : ℤ) else x.abs)
  by_cases e : x.abs = 0 <;> cases x.neg <;> simp [e]

theorem Scalar.int (z : ℤ) : Scalar (Q.integer z) (z*2^64) := by
  intro h
  exact (checked_value (a:=z * (radixQ : ℤ)) (s:=false) h).2.2

theorem Scalar.add (hx : Scalar x a) (hy : Scalar y b) :
    Scalar (computeQ .plus x y) (a+b) := by
  intro h
  obtain ⟨c,_,v⟩ := checked_value (a:=x.num+y.num) (s:=x.bad || y.bad) h
  obtain ⟨i,j⟩ := Bool.or_eq_false_iff.mp c
  exact v.trans (by rw [hx i,hy j])

theorem Scalar.sub (hx : Scalar x a) (hy : Scalar y b) :
    Scalar (computeQ .minus x y) (a-b) := by
  intro h
  obtain ⟨c,_,v⟩ := checked_value (a:=x.num-y.num) (s:=x.bad || y.bad) h
  obtain ⟨i,j⟩ := Bool.or_eq_false_iff.mp c
  exact v.trans (by rw [hx i,hy j])

theorem Scalar.mul (hx : Scalar x a) (hy : Scalar y b) :
    Scalar (computeQ .times x y) (FixedPoint.mul 64 a b) := by
  intro h
  obtain ⟨c,_,v⟩ := checked_value (a:=(x.num*y.num).tdiv (radixQ : ℤ)) (s:=x.bad || y.bad) h
  obtain ⟨i,j⟩ := Bool.or_eq_false_iff.mp c
  exact v.trans (by rw [hx i,hy j]; rfl)

theorem Scalar.div (hx : Scalar x a) (hy : Scalar y b) :
    Scalar (computeQ .divide x y) (FixedPoint.div 64 a b) := by
  rw [computeQ]
  split
  · intro h; contradiction
  intro h
  obtain ⟨c,_,v⟩ := checked_value (a:=(x.num*(radixQ : ℤ)).tdiv y.num) (s:=x.bad || y.bad) h
  obtain ⟨i,j⟩ := Bool.or_eq_false_iff.mp c
  exact v.trans (by rw [hx i,hy j]; rfl)

theorem positive_value (hx : Scalar x a) (pos : x.positive) :
    0 < a ∧ (computeQ .root x zero).bad = false ∧
    (computeQ .root x zero).num = FixedPoint.sqrtRaw 64 a.toNat := by
  simp only [Q.positive,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at pos
  have e : a = x.abs := by rw [← hx pos.1.1,Q.num,pos.1.2]; rfl
  have b : Nat.sqrt (x.abs * radixQ) < radixQ*radixQ := by
    apply Nat.sqrt_lt.mpr
    have p := Nat.mul_lt_mul_of_pos_right (raw_le x) (show 0 < radixQ by decide)
    exact p.trans_le (by decide)
  rw [e]
  refine ⟨by omega,by simp [computeQ,Q.raw,pos.1.1,pos.1.2],?_⟩
  rw [computeQ,Q.num,raw_exact b,FixedPoint.sqrtRaw,FixedPoint.isqrt_eq,Int.toNat_natCast]
  rfl

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
