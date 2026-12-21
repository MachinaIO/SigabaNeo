import PE.ExpLUT.Practical.FastTransform.RawLDL
import PE.ExpLUT.Practical.FastTransform.Ranges
import PE.ExpLUT.Practical.FastTransform.Column

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

theorem raw_pivot (hf : bits P = 64) (a : Ranges d I P) (j : Fin p.n) (k : Fin p.mBar) :
    0 < (rawLDL d I P j).D k := by
  have hp : 0 < (factorsQ d I P j).D k :=
    lt_of_lt_of_le (by norm_num) ((a.schur j).pivots k).1
  rw [← read_ldl d I hf] at hp
  change 0 < decode 64 ((rawLDL d I P j).D k) at hp
  unfold decode at hp
  exact_mod_cast (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2^64)).mp hp

def rawLower (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) (i k : Fin p.mBar) :=
  IntegerLDL.scaled 64 (rawLDL d I P j) k i

theorem read_lower (hf : bits P = 64) (a : Ranges d I P) (j : Fin p.n) (i k : Fin p.mBar) :
    readC (rawLower d I P j i k) = lowerQ d I P j i k := by
  rw [rawLower,readC,IntegerLDL.scaled_eq _ _ _ _ (raw_pivot hf a j k).le,read_ldl d I hf,lowerQ]

def whiteWord (z : ℤ) : WordC := ⟨mul 64 (z*rawOne) (2^16),0⟩

theorem read_white (z : ℤ) : readC (whiteWord z) = (decode 48 z:ℂ) := by
  have h : mul 64 (z*rawOne) (2^16) = z * 2^16 := by
    rw [mul,rawOne,mul_right_comm,Int.mul_tdiv_cancel _ (by norm_num : (2:ℤ)^64 ≠ 0)]
  rw [whiteWord,h,read_realC]
  apply congrArg Complex.ofReal
  unfold decode
  push_cast
  ring

def rawWhite (d : ℕ) (P : Profile p) (x : Seeds P) (a : SpectralSampler.Row p) :=
  rawForward d (fun i => whiteWord (x (index a i)).valMinAbs)

theorem read_seed (d : ℕ) (hg : P.grid = 48) (x : Seeds P) (a : SpectralSampler.Row p)
    (j : Fin p.n) : readC (rawWhite d P x a j) = seedQ d P x a j := by
  unfold rawWhite seedQ embedding
  rw [hg]
  have h := congrFun (raw_forward d (fun i : Fin p.n => whiteWord (x (index a i)).valMinAbs)) j
  unfold unpackRow at h
  simp only [read_white] at h
  exact h

def rawApply (d : ℕ) (I : Input p) (P : Profile p) (x : Seeds P) (i : SpectralSampler.Row p)
    (j : Fin p.n) : WordC :=
  let w := rawWhite d P x
  match i with
  | .inr k => scaleC (w (.inr k) j) (rawBottom P)
  | .inl a =>
    let v := sumC Finset.univ fun k => cmul (rawTrap d I.T j k a) (w (.inr k) j)
    plusC (scaleC v (rawCross P)) (sumC (Finset.univ.filter (fun k => k ≤ a)) fun k =>
      cmul (rawLower d I P j a k) (w (.inl k) j))

theorem read_apply (hf : bits P = 64) (hg : P.grid = 48) (a : Ranges d I P)
    (x : Seeds P) (i : SpectralSampler.Row p) :
    unpackRow (rawApply d I P x i) = applyQ d I P (seedQ d P x) i := by
  funext j
  cases i with
  | inl i =>
    rw [through_diagonal]
    simp only [unpackRow,rawApply,read_plus,read_scale,read_sum,read_mul,read_trap,read_seed d hg,
      read_lower hf a,read_cross hf,scaledPart,trapPart]
  | inr k =>
    simp only [unpackRow,rawApply,read_scale,read_seed d hg,read_bottom hf,applyQ]

def rawCenters (d : ℕ) (I : Input p) (P : Profile p) (x : Seeds P) (i : Coordinate p) :=
  (rawInverse d (rawApply d I P x i.1) i.2).re

theorem read_centers (hf : bits P = 64) (hg : P.grid = 48) (a : Ranges d I P) :
    rawCenters d I P = centersQ d I P := by
  funext x i
  rw [rawCenters,raw_center,read_apply hf hg a,centersQ]

def rawScheme (d : ℕ) (I : Input p) (P : Profile p) : Scheme p :=
  { fastScheme d I P with transform := rawCenters d I P }

theorem raw_scheme (hf : bits P = 64) (hg : P.grid = 48) (a : Ranges d I P) :
    rawScheme d I P = fastScheme d I P := by
  rw [rawScheme,read_centers hf hg a]
  rfl

open BlockSampler Cslib SigabaNeo.Encode SigabaNeo.Tape.Reject FiniteSampler
variable [NeZero p.q]

def rawColumn (d : ℕ) (I : Input p) (P : Profile p) (D : Tables p) : Draw (Option (Column p)) :=
  (FiniteSampler.perturb D (rawScheme d I P)).attempt (FiniteSampler.width * (GPV.schedule p).length) fun y =>
    let v := syndrome I y
    ((steps D v (GPV.schedule p) ⟨0,0⟩).map
      (Option.map fun z => y + stack I.T (finish P.ok v z))).read

omit [NeZero p.q] in
theorem raw_column (hf : bits P = 64) (hg : P.grid = 48) (a : Ranges d I P) (D : Tables p) :
    rawColumn d I P D = columnQ d I P D := by
  rw [rawColumn,raw_scheme hf hg a,columnQ]

theorem raw_exact (hf : bits P = 64) (hg : P.grid = 48) (a : Ranges d I P) (D : Tables p)
    (w : List Bool) (hw : w.length = (rawColumn d I P D).size)
    {x : Column p} (hx : (rawColumn d I P D).read w = some x) : row I x = I.u := by
  rw [raw_column hf hg a] at hw hx
  exact column_exactQ d I P D w hw hx

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
