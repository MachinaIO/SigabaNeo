import PE.ExpLUT.Practical.FastWords.Real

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

structure C where
  re : Q
  im : Q

def C.valid (x : C) : Prop := ¬x.re.bad ∧ ¬x.im.bad
def C.star (x : C) : C := ⟨x.re,x.im.flip⟩
def C.plus (x y : C) : C := ⟨x.re.plus y.re,x.im.plus y.im⟩
def C.minus (x y : C) : C := ⟨x.re.minus y.re,x.im.minus y.im⟩
def C.times (x y : C) : C :=
  ⟨(x.re.times y.re).minus (x.im.times y.im),(x.re.times y.im).plus (x.im.times y.re)⟩
def C.scale (x : C) (s : Q) : C := ⟨x.re.times s,x.im.times s⟩
def C.over (x : C) (s : Q) : C := ⟨x.re.over s,x.im.over s⟩
def realC (x : Q) : C := ⟨x,q0⟩
def c0 := realC q0
def c1 := realC q1

structure Rel (x : C) (a : ℂ) : Prop where
  re : Rep x.re a.re
  im : Rep x.im a.im

variable {x y : C} {a b : ℂ} {s : ℝ} {z : Q}

theorem Rel.valid (h : Rel x a) : x.valid := ⟨h.re.clean,h.im.clean⟩
theorem Rel.star (h : Rel x a) : Rel x.star (conj a) := ⟨h.re,h.im.flip⟩
theorem real_rel (h : Rep z s) : Rel (realC z) s := ⟨h,repZero⟩
theorem rel0 : Rel c0 0 := ⟨repZero,repZero⟩
theorem rel1 : Rel c1 1 := ⟨repOne,repZero⟩

theorem Rel.plus (hx : Rel x a) (hy : Rel y b) (h : ‖a+b‖ < 2^64) :
    Rel (x.plus y) (a+b) :=
  ⟨hx.re.plus hy.re ((Complex.abs_re_le_norm (a+b)).trans_lt h),
    hx.im.plus hy.im ((Complex.abs_im_le_norm (a+b)).trans_lt h)⟩

theorem Rel.minus (hx : Rel x a) (hy : Rel y b) (h : ‖a-b‖ < 2^64) :
    Rel (x.minus y) (a-b) :=
  ⟨hx.re.minus hy.re ((Complex.abs_re_le_norm (a-b)).trans_lt h),
    hx.im.minus hy.im ((Complex.abs_im_le_norm (a-b)).trans_lt h)⟩

theorem Rel.times (hx : Rel x a) (hy : Rel y b) (h : ‖a‖*‖b‖ < 2^64)
    (hu : ‖LDL.times 64 a b‖ < 2^64) : Rel (x.times y) (LDL.times 64 a b) := by
  have hh {r t : ℝ} (hr : |r| ≤ ‖a‖) (ht : |t| ≤ ‖b‖) : |r*t| < 2^64 := by
    rw [abs_mul]
    exact (mul_le_mul hr ht (abs_nonneg _) (norm_nonneg _)).trans_lt h
  have ha := Complex.abs_re_le_norm a
  have ha' := Complex.abs_im_le_norm a
  have hb := Complex.abs_re_le_norm b
  have hb' := Complex.abs_im_le_norm b
  exact ⟨(hx.re.times hy.re (hh ha hb)).minus (hx.im.times hy.im (hh ha' hb'))
      ((Complex.abs_re_le_norm (LDL.times 64 a b)).trans_lt hu),
    (hx.re.times hy.im (hh ha hb')).plus (hx.im.times hy.re (hh ha' hb))
      ((Complex.abs_im_le_norm (LDL.times 64 a b)).trans_lt hu)⟩

theorem Rel.small (hx : Rel x a) (hy : Rel y b) (h : ‖a‖*‖b‖ ≤ 2^63) :
    Rel (x.times y) (LDL.times 64 a b) :=
  hx.times hy (h.trans_lt (by norm_num)) ((times_bound _ _).trans_lt
    ((add_le_add h le_rfl).trans_lt (by norm_num [LDL.ulp])))

theorem Rel.scale (hx : Rel x a) (hz : Rep z s) (h : ‖a‖*|s| < 2^64) :
    Rel (x.scale z) (LDL.roundC 64 (a*s)) := by
  have hh {r : ℝ} (hr : |r| ≤ ‖a‖) : |r*s| < 2^64 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans_lt h
  constructor
  · simpa [C.scale,LDL.roundC] using hx.re.times hz (hh (Complex.abs_re_le_norm _))
  · simpa [C.scale,LDL.roundC] using hx.im.times hz (hh (Complex.abs_im_le_norm _))

theorem Rel.over (hx : Rel x a) (hz : Rep z s) (hs : s ≠ 0)
    (h : ‖LDL.roundC 64 (a/s)‖ < 2^64) : Rel (x.over z) (LDL.roundC 64 (a/s)) := by
  have h₁ := (Complex.abs_re_le_norm _).trans_lt h
  have h₂ := (Complex.abs_im_le_norm _).trans_lt h
  simp only [LDL.roundC,Complex.div_ofReal_re,Complex.div_ofReal_im] at h₁ h₂ ⊢
  exact ⟨hx.re.over hz hs h₁,hx.im.over hz hs h₂⟩

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
