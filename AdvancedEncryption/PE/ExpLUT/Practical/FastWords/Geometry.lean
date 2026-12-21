import PE.ExpLUT.Practical.FastWords.RoundTables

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

def digitPower (p : Params) : ℕ → Q
  | 0 => q1
  | k+1 => (digitPower p k).times (Q.int p.betaG)

def digitNorm (p : Params) : ℕ → Q
  | 0 => q1
  | k+1 => (digitNorm p k).plus ((digitPower p (k+1)).times (digitPower p (k+1)))

def rawNorm (p : Params) (j : ℕ) := sqrtRaw 64 (GPV.normSq p j*R)

structure Geometry (P : Profile p) : Prop where
  count : 0 < p.digitsPerLimb
  base : p.betaG < R
  power : ∀ i < p.digitsPerLimb, p.betaG^i ≤ 2^20
  norm : ∀ i < p.digitsPerLimb, 0 < GPV.normSq p i ∧ GPV.normSq p i ≤ 2^41
  primes : ∀ i : Tower p, 0 < p.qPrimes.get i ∧ p.qPrimes.get i < 2^30
  input : ⌊(P.gadgetStd:ℝ)*unit⌋₊ ≤ 2^15*R
  widths : ∀ e, R ≤ gadgetSigma P e ∧ gadgetSigma P e < 8*R
  initialized : Initialized P factors

theorem int_prod (a b : ℕ) : (a*R)*(b*R)/R = a*b*R := by
  rw [← mul_assoc,mul_right_comm a R b,Nat.mul_div_cancel _ (by decide)]

theorem digit_power (g : Geometry P) (hk : k < p.digitsPerLimb) :
    NatRep (digitPower p k) (p.betaG^k * R) := by
  induction k with
  | zero => simpa [digitPower,q1] using raw_pos (n := 1) (by decide)
  | succ k ih =>
    have h := (ih (by omega)).times (raw_pos g.base)
    rw [int_prod,← pow_succ] at h
    exact h ((Nat.mul_le_mul_right _ (g.power _ hk)).trans_lt (by decide))

theorem norm_step (p : Params) (k : ℕ) :
    GPV.normSq p (k+1) = GPV.normSq p k + p.betaG^(k+1)*p.betaG^(k+1) := by
  rw [GPV.normSq,GPV.normSq,Finset.sum_range_succ,← pow_add,two_mul]

theorem digit_norm (g : Geometry P) (hk : k < p.digitsPerLimb) :
    NatRep (digitNorm p k) (GPV.normSq p k * R) := by
  induction k with
  | zero => simpa [GPV.normSq,digitNorm,q1] using raw_pos (n := 1) (by decide)
  | succ k ih =>
    have ht := digit_power g hk
    have h := ht.times ht
    rw [int_prod] at h
    have hu := (Nat.mul_le_mul_right R (g.norm _ hk).2).trans_lt (by decide : 2^41*R < limit)
    rw [norm_step,Nat.add_mul] at hu ⊢
    exact (ih (by omega)).plus (h ((Nat.le_add_left _ _).trans_lt hu)) hu

theorem raw_norm (g : Geometry P) (hk : k < p.digitsPerLimb) :
    NatRep (digitNorm p k).sqrt (rawNorm p k) ∧ 0 < rawNorm p k ∧ rawNorm p k < 2^86 := by
  refine ⟨(digit_norm g hk).sqrt,?_⟩
  obtain ⟨h₁,h₂⟩ := g.norm _ hk
  rw [rawNorm,sqrtRaw,isqrt_eq]
  constructor
  · change 1 ≤ _
    rw [Nat.le_sqrt]
    unfold R FixedPoint.Limbs.radix
    omega
  · rw [Nat.sqrt_lt]
    unfold R FixedPoint.Limbs.radix
    omega

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
