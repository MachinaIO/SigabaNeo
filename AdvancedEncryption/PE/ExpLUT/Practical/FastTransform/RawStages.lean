import PE.ExpLUT.Practical.FastTransform.Raw

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

abbrev Words := ℕ → WordC

def rawRead (x : Fin n → WordC) (i : ℕ) : WordC :=
  if h : i < n then x ⟨i,h⟩ else ⟨0,0⟩

def unpackRow (x : Fin n → WordC) : Fin n → ℂ := fun i => readC (x i)

theorem raw_read (x : Fin n → WordC) (i : ℕ) :
    readC (rawRead x i) = readRow (unpackRow x) i := by
  unfold rawRead readRow
  split
  · rfl
  · apply Complex.ext <;> simp [readC,IntegerLDL.read,decode]

/-- Stage body with the same four integer products per complex product as C.
The right branch uses subtraction after those products have been truncated. -/
def rawStages (n : ℕ) (r x : Words) : ℕ → ℕ → ℕ → WordC
  | 0, base, _ => x base
  | k+1, base, j =>
    let i := j % 2^k
    let left := rawStages n r x k base i
    let right := cmul (rawStages n r x k (base+2^k) i) (r (i*(2*n / 2^(k+1))))
    if j < 2^k then plusC left right else IntegerLDL.sub left right

theorem raw_stages {r x : Words} {r' x' : RowData}
    (hr : ∀ i, readC (r i) = r' i) (hx : ∀ i, readC (x i) = x' i) (b j : ℕ) :
    readC (rawStages n r x d b j) = stages (tw n r') x' d b j := by
  induction d generalizing b j with
  | zero => exact hx b
  | succ k ih =>
    rw [rawStages,stages]
    simp only [select,tw]
    split <;> simp only [read_plus,read_minus,read_mul,ih,hr]

def rawForward (d : ℕ) (x : Fin n → WordC) (j : Fin n) :=
  let r := rawRoots n d
  rawStages n r (fun i => cmul (rawRead x (rev (d+1) i)) (r (rev (d+1) i))) (d+1) 0 j

def rawBefore (d : ℕ) (x : Fin n → WordC) (i : Fin n) :=
  let r := fun j => IntegerLDL.adj (rawRoots n d j)
  cmul (rawStages n r (fun j => rawRead x (rev (d+1) j)) (d+1) 0 i) (r i)

def rawInverse (d : ℕ) (x : Fin n → WordC) (i : Fin n) :=
  IntegerLDL.divide 64 (rawBefore d x i) (↑n*rawOne)

theorem raw_forward (d : ℕ) (x : Fin n → WordC) :
    unpackRow (rawForward d x) = forwardQ d (unpackRow x) := by
  funext j
  apply raw_stages (raw_roots n d)
  intro i
  rw [read_mul,raw_read,raw_roots]
  rfl

theorem raw_before (d : ℕ) (x : Fin n → WordC) (i : Fin n) :
    readC (rawBefore d x i) = beforeDiv d (unpackRow x) i := by
  have h (j) : readC (IntegerLDL.adj (rawRoots n d j)) = starRow (roots n d) j := by
    rw [read_adj,raw_roots,starRow]
  unfold rawBefore beforeDiv run
  simp only [read_mul,h,raw_stages h (fun j => raw_read x (rev (d+1) j))]

theorem raw_n (n : ℕ) : decode 64 (↑n*rawOne) = (n:ℝ) := by
  unfold rawOne decode
  push_cast
  field_simp
  norm_num

theorem raw_inverse (d : ℕ) (x : Fin n → WordC) :
    unpackRow (rawInverse d x) = inverseQ d (unpackRow x) := by
  funext i
  have hp : (n:ℤ) * rawOne ≠ 0 := by
    have : 0 < n := Nat.zero_lt_of_lt i.isLt
    unfold rawOne
    positivity
  unfold inverseQ
  rw [← raw_before]
  simp only [unpackRow,rawInverse,readC,IntegerLDL.read,IntegerLDL.divide,LDL.roundC,
    ← Complex.ofReal_natCast]
  apply Complex.ext <;> simp only [FixedPoint.div_eq _ _ _ hp,raw_n,
    Complex.div_ofReal_re,Complex.div_ofReal_im]

theorem raw_center (d : ℕ) (x : Fin n → WordC) (i : Fin n) :
    (rawInverse d x i).re = centerInt d (unpackRow x) i := by
  have he := congrArg (fun v : Fin n → ℂ => (v i).re) (raw_inverse d x)
  change decode 64 (rawInverse d x i).re = (inverseQ d (unpackRow x) i).re at he
  rw [← center_decode,decode] at he
  exact_mod_cast (div_left_inj' (by positivity : (2:ℝ)^64 ≠ 0)).mp he

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
