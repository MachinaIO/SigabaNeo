import PE.ExpLUT.Practical.FastTransform.Roots

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

def readRow (x : Fin n → ℂ) (i : ℕ) : ℂ := if h : i < n then x ⟨i,h⟩ else 0

@[simp] theorem read_fin (x : Fin n → ℂ) (i : Fin n) : readRow x i.val = x i := by
  simp [readRow]

def twist (r x : RowData) (i : ℕ) := LDL.times 64 (x i) (r i)

/-- Bit-reversal reorder and all ascending spans, before the optional finish. -/
def run (d n : ℕ) (r x : RowData) :=
  stages (tw n r) (fun i => x (rev d i)) d 0

theorem run_eq (r x : RowData) (j : ℕ) : run d n r x j = radix (tw n r) d x j :=
  reordered _ _ _

/-- Parameter d follows the project's half-angle convention N = 2^(d+1). -/
def forwardQ (d : ℕ) (x : Fin n → ℂ) (j : Fin n) :=
  let r := roots n d
  run (d+1) n r (twist r (readRow x)) j

def beforeDiv (d : ℕ) (x : Fin n → ℂ) (i : Fin n) :=
  let r := starRow (roots n d)
  LDL.times 64 (run (d+1) n r (readRow x) i) (r i)

def inverseQ (d : ℕ) (x : Fin n → ℂ) (i : Fin n) :=
  LDL.roundC 64 (beforeDiv d x i / (n:ℂ))

def centerInt (d : ℕ) (x : Fin n → ℂ) (i : Fin n) :=
  trunc ((beforeDiv d x i).re / n * 2^64)

theorem center_decode (d : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    (centerInt d x i : ℝ)/2^64 = (inverseQ d x i).re := by
  unfold inverseQ LDL.roundC centerInt
  simp only [← Complex.ofReal_natCast,Complex.div_ofReal_re]
  rfl

/-- Linear forward coefficient with all Q64.64 twiddles retained. -/
def F (p : Params) (d : ℕ) (j i : Fin p.n) :=
  let r := roots p.n d
  path (tw p.n r) (d+1) j i * r i

/-- Inverse coefficient in adjoint notation. The path indices are reversed. -/
def S (p : Params) (d : ℕ) (j i : Fin p.n) :=
  let r := starRow (roots p.n d)
  conj (path (tw p.n r) (d+1) i j * r i)

def embedding (d : ℕ) (x : Fin n → ℝ) := forwardQ d (fun i => (x i : ℂ))

/-- Trap data in the slot-major ordering consumed by factorBlocks. -/
def slots (d : ℕ) (T : Trap p) (j : Fin p.n) : Coefs p :=
  fun k a => embedding d (trapRow T a k) j

def factorsQ (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) :=
  LDL.factor 64 (LDL.assemble 64 (base P) (alpha P) (slots d I.T j))

def lowerQ (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) (a k : Fin p.mBar) :=
  let coeffs := factorsQ d I P j
  LDL.scaled 64 (coeffs.D k) (coeffs.L k a)

theorem lower_zero (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) {a k : Fin p.mBar}
    (h : a < k) : lowerQ d I P j a k = 0 := by
  have ht := LDL.unit_lower 64 (LDL.assemble 64 (base P) (alpha P) (slots d I.T j))
  have he : (factorsQ d I P j).L k a = 0 := ht.2 k a h
  simp [lowerQ,he,LDL.scaled,LDL.roundC,qzero]
  rfl

def seedQ (d : ℕ) (P : Profile p) (x : Seeds P) (a : SpectralSampler.Row p) :=
  embedding d (fun i => decode P.grid (x (index a i)).valMinAbs)

def applyQ (d : ℕ) (I : Input p) (P : Profile p) (w : Spectrum p) (i : SpectralSampler.Row p)
    (j : Fin p.n) : ℂ :=
  match i with
  | .inr k => LDL.roundC 64 (w (.inr k) j * bottomRoot P)
  | .inl a =>
    let v := ∑ k, LDL.times 64 (slots d I.T j k a) (w (.inr k) j)
    LDL.roundC 64 (v * SpectralSampler.cross P) +
      ∑ k, LDL.times 64 (lowerQ d I P j a k) (w (.inl k) j)

def centersQ (d : ℕ) (I : Input p) (P : Profile p) (x : Seeds P) (i : Coordinate p) :=
  centerInt d (applyQ d I P (seedQ d P x) i.1) i.2

def fastScheme (d : ℕ) (I : Input p) (P : Profile p) : Scheme p :=
  { scheme I P with
    transform := centersQ d I P
    residual := ∑ j, LDL.frobenius (LDL.gram 64 (factorsQ d I P j))
      (LDL.covariance (base P) (alpha P) (slots d I.T j)) }

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
