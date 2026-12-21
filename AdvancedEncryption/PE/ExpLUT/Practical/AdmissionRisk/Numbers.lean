import PE.ExpLUT.Practical.AdmissionRisk.Transfer
import PE.ExpLUT.Practical.AdmissionRisk.Arithmetic

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

theorem numeric_at {L l q R : ℕ} (hR : 0 < R)
    (ha : ArithmeticAt p.n p.mBar p.tau k L l q R) :
    p.n * ceiling p k L ≤ 1/((R:ℝ)*2) * (threshold k l ((q:ℝ)/10) + threshold k l ((q:ℝ)/10)) := by
  unfold ArithmeticAt at ha
  have hx : (R:ℝ) * (p.n:ℝ) * (p.mBar.ascFactorial k:ℝ) * (p.tau.ascFactorial k:ℝ) *
      ((p.n:ℝ)*229^2*(L:ℝ)^2)^k ≤ (k.factorial:ℝ)*(25*(q:ℝ)^2*(l:ℝ)^2)^k := by
    exact_mod_cast ha
  have h := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ gauss k * ((2:ℝ)/2500)^k by have := gauss_pos k; positivity)
  have hh (v : ℝ) : 1/((R:ℝ)*2) * (v+v) = 1/(R:ℝ) * v := by
    field_simp
    ring
  rw [hh, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ceiling, threshold]
  have h₁ : (4.58^2*(p.n:ℝ)/2)^k * (2*(L:ℝ))^k * (2*(L:ℝ))^k =
      ((2:ℝ)/2500)^k * ((p.n:ℝ)*229^2*(L:ℝ)^2)^k := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1; ring
  have h₂ : (l:ℝ)^k * (2*(l:ℝ))^k * (((q:ℝ)/10)^2)^k =
      ((2:ℝ)/2500)^k * (25*(q:ℝ)^2*(l:ℝ)^2)^k := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1; ring
  convert h using 1
  · linear_combination (gauss k * (R:ℝ) * (p.n:ℝ) * (p.mBar.ascFactorial k:ℝ) *
      (p.tau.ascFactorial k:ℝ)) * h₁
  · linear_combination (gauss k * (k.factorial:ℝ)) * h₂

theorem numeric {L l q r : ℕ}
    (ha : Arithmetic p.n p.mBar p.tau k L l q r) :
    p.n * ceiling p k L ≤ 1/(2:ℝ)^(r+1) * (threshold k l ((q:ℝ)/10) + threshold k l ((q:ℝ)/10)) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_succ] using
    numeric_at (p := p) (R := 2^r) (by positivity) (L := L) (l := l) (k := k) (q := q) ha

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
