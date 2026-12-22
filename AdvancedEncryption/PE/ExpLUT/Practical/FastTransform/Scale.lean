import PE.ExpLUT.Practical.FastTransform.RawLDL

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- All magnitudes and divisors used by Scale.init, including the intermediate
square before the final division in the computation of alpha. -/
def ScaleRange (P : Profile p) : Prop :=
  let g := rawSquare P.gadgetStd
  let m := mul 64 g g
  let ok := fun z : ℤ => 0 < z ∧ z < 2^128
  ok (rawQ p.sigma) ∧ ok (rawQ P.roundingStd) ∧ ok (rawQ P.gadgetStd) ∧
  ok (rawSquare p.sigma) ∧ ok (rawSquare P.roundingStd) ∧ ok g ∧ ok (rawBase P) ∧
  ok (rawD P) ∧ ok m ∧ ok (FixedPoint.div 64 m (rawD P)) ∧ ok (rawAlpha P) ∧
  ok (rawBottom P) ∧ ok (-rawCross P)

theorem scale_safe (hf : bits P = 64)
    (hs : 0 < rawQ p.sigma ∧ rawQ p.sigma < 2^94)
    (hr : 0 < rawQ P.roundingStd ∧ rawQ P.roundingStd < 2^68)
    (hg : 0 < rawQ P.gadgetStd ∧ rawQ P.gadgetStd < 2^79)
    (h₀ : 0 < rawSquare p.sigma ∧ rawSquare p.sigma < 2^128)
    (h₁ : 0 < rawSquare P.roundingStd ∧ rawSquare P.roundingStd < 2^128)
    (h₂ : 0 < rawSquare P.gadgetStd ∧ rawSquare P.gadgetStd < 2^128)
    (h₃ : 0 < mul 64 (rawSquare P.gadgetStd) (rawSquare P.gadgetStd) ∧
      mul 64 (rawSquare P.gadgetStd) (rawSquare P.gadgetStd) < 2^128)
    (h₄ : 0 < rawD P)
    (h₅ : 0 < FixedPoint.div 64 (mul 64 (rawSquare P.gadgetStd) (rawSquare P.gadgetStd)) (rawD P))
    (ha : alpha P < 2^64) (hb : 0 < bottomRoot P ∧ bottomRoot P < 2^64)
    (hc : -2^64 < SpectralSampler.cross P ∧ SpectralSampler.cross P < 0) : ScaleRange P := by
  rw [← read_alpha hf,decode] at ha
  rw [← read_bottom hf,decode] at hb
  rw [← read_cross hf,decode] at hc
  have ha' : rawAlpha P < 2^128 := by
    exact_mod_cast (show (rawAlpha P:ℝ) < 2^128 by linarith)
  have hb' : 0 < rawBottom P ∧ rawBottom P < 2^128 := by
    exact_mod_cast (show 0 < (rawBottom P:ℝ) ∧ (rawBottom P:ℝ) < 2^128 by constructor <;> linarith)
  have hc' : 0 < -rawCross P ∧ -rawCross P < 2^128 := by
    exact_mod_cast (show 0 < -(rawCross P:ℝ) ∧ -(rawCross P:ℝ) < 2^128 by constructor <;> linarith)
  simp only [ScaleRange,rawAlpha,rawD,rawBase] at *
  refine ⟨by omega,by omega,by omega,h₀,h₁,h₂,by omega,by omega,h₃,by omega,by omega,hb',hc'⟩

theorem small_scale : ScaleRange smallProfile := by
  obtain ⟨_,b,c,a⟩ := small_raw smallProfile rfl rfl rfl rfl
  refine scale_safe rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num [a])
    (by norm_num [b]) (by norm_num [c]) <;> decide +kernel

theorem noisy_scale : ScaleRange noisyProfile := by
  obtain ⟨_,b,c,a⟩ := small_raw noisyProfile rfl rfl rfl rfl
  refine scale_safe rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num [a])
    (by norm_num [b]) (by norm_num [c]) <;> decide +kernel

theorem calendar_scale : ScaleRange calendarProfile := by
  obtain ⟨_,b,c,a⟩ := calendar_raw calendarProfile rfl rfl rfl rfl
  refine scale_safe rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num [a])
    (by norm_num [b]) (by norm_num [c]) <;> decide +kernel

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
