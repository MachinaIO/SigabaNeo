import PE.ExpLUT.Practical.FastTransform.Model

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- Signed integer pairs, with a common binary scale of 64 fractional bits. -/
abbrev WordC := IntegerLDL.Pair
abbrev readC := IntegerLDL.read 64
abbrev cmul := IntegerLDL.times 64
abbrev scaleC := IntegerLDL.scale 64

def plusC (x y : WordC) : WordC := ⟨x.re + y.re,x.im + y.im⟩
def sumC {ι : Type} (s : Finset ι) (x : ι → WordC) : WordC :=
  ⟨∑ i ∈ s, (x i).re, ∑ i ∈ s, (x i).im⟩

theorem read_plus (x y : WordC) : readC (plusC x y) = readC x + readC y := by
  apply Complex.ext <;> simp [readC,IntegerLDL.read,plusC,add_exact]

theorem read_minus (x y : WordC) :
    readC (IntegerLDL.sub x y) = readC x - readC y := by
  apply Complex.ext <;> simp [readC,IntegerLDL.read,IntegerLDL.sub,sub_exact]

theorem read_sum {ι : Type} (s : Finset ι) (x : ι → WordC) :
    readC (sumC s x) = ∑ i ∈ s, readC (x i) := by
  apply Complex.ext <;> simp [readC,IntegerLDL.read,sumC,decode,Finset.sum_div]

theorem read_adj (x : WordC) : readC (IntegerLDL.adj x) = conj (readC x) := by
  apply Complex.ext <;> simp [IntegerLDL.adj,readC,IntegerLDL.read,decode,neg_div]

theorem read_mul (x y : WordC) :
    readC (cmul x y) = LDL.times 64 (readC x) (readC y) := by
  apply Complex.ext <;>
    simp [readC,IntegerLDL.read,cmul,IntegerLDL.times,LDL.times,sub_exact,add_exact,mul_eq]

theorem read_scale (x : WordC) (z : ℤ) :
    readC (scaleC x z) = LDL.roundC 64 (readC x * decode 64 z) := by
  apply Complex.ext <;> simp [readC,IntegerLDL.read,scaleC,IntegerLDL.scale,LDL.roundC,mul_eq]

def rawOne : ℤ := 2^64
def rawHalfRoot (a : ℤ) : ℤ := sqrtRaw 64 (mul 64 a (2^63)).toNat

theorem raw_root (z : ℤ) :
    decode 64 ↑(sqrtRaw 64 z.toNat) = root 64 (decode 64 z) := by
  by_cases h : 0 ≤ z
  · rw [← root_decode,Int.toNat_of_nonneg h]
  have hz : decode 64 z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge h)
    (by positivity)
  rw [root,Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hz (by positivity))]
  simp [Int.toNat_of_nonpos (le_of_not_ge h),sqrtRaw,isqrt_eq,decode]

theorem raw_half (a : ℤ) : decode 64 (rawHalfRoot a) = half (decode 64 a) := by
  rw [rawHalfRoot,raw_root,mul_eq,half,show decode 64 (2^63) = 2⁻¹ by norm_num [decode],
    div_eq_mul_inv]

def rawPrimitive : ℕ → WordC
  | 0 => ⟨0,rawOne⟩
  | d+1 => ⟨rawHalfRoot (rawOne + (rawPrimitive d).re),rawHalfRoot (rawOne - (rawPrimitive d).re)⟩

theorem raw_one : decode 64 rawOne = 1 := by norm_num [decode,rawOne]

theorem raw_primitive (d : ℕ) : readC (rawPrimitive d) = primitive d := by
  induction d with
  | zero => apply Complex.ext <;> norm_num [rawPrimitive,primitive,readC,IntegerLDL.read,decode,rawOne]
  | succ d ih =>
    have h : decode 64 (rawPrimitive d).re = (primitive d).re := congrArg Complex.re ih
    apply Complex.ext <;>
      simp only [rawPrimitive,primitive,readC,IntegerLDL.read,raw_half,add_exact,sub_exact,raw_one,h]

def rawPower (w : WordC) : ℕ → WordC
  | 0 => ⟨rawOne,0⟩
  | i+1 => cmul (rawPower w i) w

theorem raw_power (w : WordC) (i : ℕ) : readC (rawPower w i) = power i (readC w) := by
  induction i with
  | zero => apply Complex.ext <;> norm_num [rawPower,readC,IntegerLDL.read,power,decode,rawOne]
  | succ i ih => rw [rawPower,read_mul,ih,power]

def turnC (z : WordC) : ℕ → WordC
  | 0 => z
  | k+1 => ⟨-(turnC z k).im,(turnC z k).re⟩

theorem raw_turn (z : WordC) (k : ℕ) :
    readC (turnC z k) = Complex.I^k * readC z := by
  induction k with
  | zero => simp [turnC]
  | succ k ih =>
    rw [pow_succ',mul_assoc,← ih,turnC]
    apply Complex.ext <;> simp [readC,IntegerLDL.read,decode,neg_div]

/-- The second quadrant rotates the first once. Two more quadrants
are obtained by exact negation. -/
def rawRoots (n d i : ℕ) := turnC (rawPower (rawPrimitive d) (i%(n/2))) (i/(n/2))

theorem raw_roots (n d i : ℕ) : readC (rawRoots n d i) = roots n d i := by
  rw [rawRoots,raw_turn,raw_power,raw_primitive,roots]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
