import PE.ExpLUT.Practical.FastWords.Scalar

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

def NatRep (x : Q) (n : ℕ) := Good x (n:ℤ)
def Whole (x : Q) (a : ℤ) := Good x (a*rawOne)

variable {x y : Q} {a b : ℤ}

theorem NatRep.val (h : NatRep x n) : x.mag.val = n := by
  simpa only [Int.natAbs_natCast] using Good.mag h

theorem NatRep.pos (h : NatRep x n) (hn : 0 < n) : x.positive :=
  Good.pos h (by exact_mod_cast hn)

theorem NatRep.sqrt (h : NatRep x n) : NatRep x.sqrt (sqrtRaw 64 n) := by
  simpa only [Int.toNat_natCast,NatRep] using Good.sqrt h (Int.natCast_nonneg n)

theorem NatRep.fit (h : n < limit) : FitsZ ↑n := by
  rwa [FitsZ,Int.natAbs_natCast]

theorem NatRep.times (hx : NatRep x n) (hy : NatRep y m) (h : n*m/R < limit) :
    NatRep (x.times y) (n*m/R) := by
  have he : mul 64 (↑n) (↑m) = ↑(n*m/R) := by
    rw [mul,← Nat.cast_mul,Int.natCast_tdiv_eq_ediv]
    simp [R,FixedPoint.Limbs.radix]
  unfold NatRep
  rw [← he]
  exact Good.times hx hy (he.symm ▸ NatRep.fit h)

theorem NatRep.over (hx : NatRep x n) (hy : NatRep y m) (hm : 0 < m) (h : n*R/m < limit) :
    NatRep (x.over y) (n*R/m) := by
  have he : FixedPoint.div 64 (↑n) (↑m) = ↑(n*R/m) := by
    rw [FixedPoint.div,show (2:ℤ)^64 = ↑R by decide,← Nat.cast_mul,Int.natCast_tdiv_eq_ediv]
    simp
  unfold NatRep
  rw [← he]
  exact Good.over hx hy (by omega) (he.symm ▸ NatRep.fit h)

theorem raw_pos (h : n < R) : NatRep (Q.int n) (n*R) := by
  unfold NatRep
  rw [Nat.cast_mul,show (↑R:ℤ) = rawOne by decide]
  exact int_good (by simpa only [Int.natAbs_natCast] using h)

theorem NatRep.plus (hx : NatRep x n) (hy : NatRep y m) (h : n+m < limit) :
    NatRep (x.plus y) (n+m) := by
  have he := NatRep.fit h
  rw [Nat.cast_add] at he
  rw [NatRep,Nat.cast_add]
  exact Good.plus hx hy he

theorem whole_fit (h : |a| < 2^64) : FitsZ (a*rawOne) := by
  rw [FitsZ,Int.natAbs_mul]
  rw [← Int.natCast_natAbs] at h
  norm_num [rawOne,limit,R,FixedPoint.Limbs.radix]
  omega

theorem Whole.times (hx : Whole x a) (hy : Whole y b) (h : |a*b| < 2^64) :
    Whole (x.times y) (a*b) := by
  have he : mul 64 (a*rawOne) (b*rawOne) = a*b*rawOne := by
    rw [mul,← mul_assoc,mul_right_comm a rawOne b,rawOne,Int.mul_tdiv_cancel _ (by norm_num)]
  rw [Whole,← he]
  exact Good.times hx hy (he.symm ▸ whole_fit h)

theorem Whole.plus (hx : Whole x a) (hy : Whole y b) (h : |a+b| < 2^64) :
    Whole (x.plus y) (a+b) := by
  have he := whole_fit h
  rw [add_mul] at he
  rw [Whole,add_mul]
  exact Good.plus hx hy he

theorem Whole.minus (hx : Whole x a) (hy : Whole y b) (h : |a-b| < 2^64) :
    Whole (x.minus y) (a-b) := by
  have he := whole_fit h
  rw [sub_mul] at he
  rw [Whole,sub_mul]
  exact Good.minus hx hy he

theorem Whole.over (hx : Whole x a) (hy : Whole y b) (hb : 0 < b)
    (h : |a| < 2^60) : Good (x.over y) ((a*rawOne).tdiv b) := by
  have he : FixedPoint.div 64 (a*rawOne) (b*rawOne) = (a*rawOne).tdiv b := by
    rw [FixedPoint.div,rawOne,Int.mul_tdiv_mul_of_pos_left _ _ (by positivity)]
  have hu : FitsZ ((a*rawOne).tdiv b) := by
    have hh := whole_fit (a := a) (by omega)
    rw [FitsZ,Int.natAbs_tdiv]
    exact (Nat.div_le_self _ _).trans_lt hh
  rw [← he]
  exact Good.over hx hy (by unfold rawOne;positivity) (he.symm ▸ hu)

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
