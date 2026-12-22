import PE.ExpLUT.Practical.FastTransform.RawStages

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

def rawQ (x : ℚ) := (x.num*rawOne).tdiv x.den

theorem read_q (x : ℚ) : decode 64 (rawQ x) = quantize 64 x := by
  unfold rawQ rawOne quantize
  rw [← trunc_div _ _ (by exact_mod_cast x.den_ne_zero),Rat.cast_def]
  push_cast
  rw [div_mul_eq_mul_div]
  norm_num

def rawSquare (x : ℚ) := mul 64 (rawQ x) (rawQ x)
def rawBase (P : Profile p) := rawSquare p.sigma - rawSquare P.roundingStd
def rawD (P : Profile p) := rawBase P - rawSquare P.gadgetStd
def rawBottom (P : Profile p) : ℤ := sqrtRaw 64 (rawD P).toNat
def rawCross (P : Profile p) := FixedPoint.div 64 (-rawSquare P.gadgetStd) (rawBottom P)
def rawAlpha (P : Profile p) :=
  let g := rawSquare P.gadgetStd
  g + FixedPoint.div 64 (mul 64 g g) (rawD P)

/-- Total integer division used for the algebraic refinement. Validation
of the positive denominator is separate from this identity. -/
theorem read_div64 (a b : ℤ) :
    decode 64 (FixedPoint.div 64 a b) = quantize 64 (decode 64 a / decode 64 b) := by
  by_cases e : b = 0
  · simp [e,FixedPoint.div,decode,quantize,trunc]
  exact FixedPoint.div_eq _ _ _ e

theorem read_square (hf : bits P = 64) (x : ℚ) :
    decode 64 (rawSquare x) = SpectralSampler.square P x := by
  rw [rawSquare,mul_eq,read_q,SpectralSampler.square,hf,pow_two]

theorem read_base (hf : bits P = 64) : decode 64 (rawBase P) = base P := by
  rw [rawBase,sub_exact,read_square hf,read_square hf,base]

theorem read_d (hf : bits P = 64) : decode 64 (rawD P) = bottom P := by
  rw [rawD,sub_exact,read_base hf,read_square hf,bottom]

theorem read_bottom (hf : bits P = 64) : decode 64 (rawBottom P) = bottomRoot P := by
  rw [rawBottom,raw_root,read_d hf,bottomRoot,hf]

theorem read_cross (hf : bits P = 64) :
    decode 64 (rawCross P) = SpectralSampler.cross P := by
  have hn (x : ℤ) : decode 64 (-x) = -decode 64 x := by simp [decode,neg_div]
  rw [rawCross,read_div64,hn,read_square hf,read_bottom hf,SpectralSampler.cross,hf]

theorem read_alpha (hf : bits P = 64) : decode 64 (rawAlpha P) = alpha P := by
  simp only [rawAlpha,add_exact,read_div64,mul_eq,read_square hf,read_d hf,alpha,hf]

def rawTrap (d : ℕ) (T : Trap p) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :=
  rawForward d (fun i => ⟨(T a k i).valMinAbs * rawOne,0⟩) j

theorem read_trap (d : ℕ) (T : Trap p) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :
    readC (rawTrap d T j k a) = slots d T j k a := by
  let x : Fin p.n → WordC := fun i => ⟨(T a k i).valMinAbs * rawOne,0⟩
  have hx : unpackRow x = fun i => (trapRow T a k i:ℂ) := by
    funext i
    apply Complex.ext <;> simp [unpackRow,x,trapRow,readC,IntegerLDL.read,decode,rawOne]
    field_simp
    norm_num
  exact congrFun ((raw_forward d x).trans (congrArg (forwardQ d) hx)) j

def rawEntry (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) (a b : Fin p.mBar) :=
  let t := rawTrap d I.T j
  let g := sumC Finset.univ (fun k => cmul (t k a) (IntegerLDL.adj (t k b)))
  IntegerLDL.sub ⟨if a = b then rawBase P else 0,0⟩ (scaleC g (rawAlpha P))

def rawAssembly (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) : IntegerLDL.Mat p.mBar :=
  let u := rawEntry d I P j
  fun a b => if a = b then ⟨(u a b).re,0⟩ else if b < a then u a b else IntegerLDL.adj (u b a)

theorem read_realC (x : ℤ) : readC ⟨x,0⟩ = (decode 64 x:ℂ) := by
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im,readC,IntegerLDL.read]
  simp [decode]

theorem read_entry (d : ℕ) (I : Input p) (hf : bits P = 64) (j : Fin p.n) (a b : Fin p.mBar) :
    readC (rawEntry d I P j a b) =
      (if a = b then (base P:ℂ) else 0) -
      LDL.roundC 64 ((∑ k, LDL.times 64 (slots d I.T j k a) (conj (slots d I.T j k b))) * alpha P) := by
  simp only [rawEntry,read_minus,read_scale,read_alpha hf,read_sum,read_mul,read_adj,read_trap,read_realC]
  split
  · rw [read_base hf]
  · simp [decode]

theorem read_assembly (d : ℕ) (I : Input p) (hf : bits P = 64) (j : Fin p.n) :
    IntegerLDL.matrix 64 (rawAssembly d I P j) =
      LDL.assemble 64 (base P) (alpha P) (slots d I.T j) := by
  funext a b
  change readC (rawAssembly d I P j a b) = _
  unfold rawAssembly LDL.assemble LDL.mirror
  dsimp only
  split
  · rw [read_realC]
    rename_i h
    have eq := read_entry d I hf j a b
    rw [ite_eq_left h] at eq
    exact congrArg (fun z : ℂ => (z.re:ℂ)) eq
  · rename_i h
    split
    · simpa only [ite_eq_right h] using read_entry d I hf j a b
    · rw [read_adj,read_entry d I hf]

def rawLDL (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) :=
  IntegerLDL.factor 64 (rawAssembly d I P j)

theorem read_ldl (d : ℕ) (I : Input p) (hf : bits P = 64) (j : Fin p.n) :
    IntegerLDL.factors 64 (rawLDL d I P j) = factorsQ d I P j := by
  rw [rawLDL,IntegerLDL.factor_eq,read_assembly d I hf,factorsQ]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
