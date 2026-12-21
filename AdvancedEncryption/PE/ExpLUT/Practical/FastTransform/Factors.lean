import PE.ExpLUT.Practical.FastTransform.Admission
import PE.ExpLUT.Practical.FastTransform.Adjoint

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {s γ K L U e t h g b δ : ℝ}
theorem resp_normQ (r : Cert d I s) (j : Fin p.n) (x : CV p.mBar) :
    energy (resp (p := p) (slots d I.T j) x) ≤ s^2 * energy x := r.spectrum j x

theorem resp_changeQ (r : Cert d I s) (hr : Near d I h)
    (hs : 0 < s) (hh : 0 < h) (j : Fin p.n) (x : CV p.mBar) :
    |energy (resp (p := p) (slots d I.T j) x) - energy (resp (p := p) (exactBlock I.T d j) x)| ≤
      (2*s*h+h^2)*energy x := by
  rw [abs_sub_comm]
  have hl := hr j x
  have hr' : ∀ a b : CV p.tau, energy (a-b) = energy (b-a) := by
    intro a b; simp [energy,norm_sub_rev]
  refine (en_change (a := h/s) (by positivity) (resp_normQ r j x) ?_).trans ?_
  · rw [hr',show (h/s)^2*(s^2*energy x) = h^2*energy x by field_simp]; exact hl
  · exact le_of_eq (by field_simp)
def upperMatrix (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) : CM p.mBar :=
  Matrix.of fun k a => conj (lowerQ d I P j a k)

theorem up_nearQ (c : Scalars P s γ K L) (r : Cert d I s) (j : Fin p.n) (x : CV p.mBar) :
    |energy (upperMatrix d I P j *ᵥ x) -
      (base P * energy x - alpha P * energy (resp (p := p) (slots d I.T j) x))| ≤ K*energy x := by
  let u : Spectrum p := Sum.elim (fun a _ => x a) (fun _ _ => 0)
  have he : energy (upperMatrix d I P j *ᵥ x) =
      LDL.form (LDL.gram 64 (factorsQ d I P j)) x := top_energyQ d I P u j
  rw [he]
  have hf := (setup r c j).2
  have hx := (form_error (LDL.gram 64 (factorsQ d I P j))
    (LDL.covariance (base P) (alpha P) (slots d I.T j)) x).trans
      (mul_le_mul_of_nonneg_right hf (en_pos x))
  rw [LDL.covariance_form] at hx
  exact hx

theorem up_triQ (c : Scalars P s γ K L) (r : Cert d I s)
    (hg : 0 < g) (hl : g ≤ base P - alpha P*s^2 - K) (hb : base P+K ≤ b)
    (j : Fin p.n) : Tri (upperMatrix d I P j) g b := by
  have ht := LDL.unit_lower 64 (LDL.assemble 64 (base P) (alpha P) (slots d I.T j))
  refine ⟨hg,?_,?_,?_,?_⟩
  · intro i k hik
    change conj (lowerQ d I P j k i) = 0
    have h0 : (factorsQ d I P j).L i k = 0 := ht.2 i k hik
    rw [lowerQ,h0,LDL.scaled,zero_mul,show LDL.roundC 64 0 = 0 by
      simp [LDL.roundC,qzero]; rfl, map_zero]
  · intro i
    have h1 : (factorsQ d I P j).L i i = 1 := ht.1 i
    let u := root 64 ((factorsQ d I P j).D i)
    have he : upperMatrix d I P j i i = (quantize 64 u : ℂ) := by
      change conj (lowerQ d I P j i i) = _
      rw [lowerQ,h1,LDL.scaled,one_mul,← Complex.conj_ofReal (quantize _ _)]
      congr 1
      apply Complex.ext <;> simp [LDL.roundC,u,qzero]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (qpos _ _ (root_nonneg _ _))]
  · intro x
    have hs : energy (resp (p := p) (slots d I.T j) x) ≤ s^2*energy x := r.spectrum j x
    linarith [(abs_le.mp (up_nearQ c r j x)).1, mul_le_mul_of_nonneg_left hs c.coeff,
      mul_le_mul_of_nonneg_right hl (en_pos x)]
  · intro x
    linarith [(abs_le.mp (up_nearQ c r j x)).2, mul_le_mul_of_nonneg_right hb (en_pos x),
      mul_nonneg c.coeff (en_pos (resp (p := p) (slots d I.T j) x))]

theorem up_idealQ (c : Scalars P s γ K L) (r : Cert d I s)
    (hr : Near d I h) (hs : 0 < s) (hh : 0 < h) (j : Fin p.n) (x : CV p.mBar) :
    |energy (upperMatrix d I P j *ᵥ x) -
      (base P * energy x - alpha P * energy (resp (p := p) (exactBlock I.T d j) x))| ≤
      (K + alpha P * (2*s*h+h^2))*energy x := by
  have ht := resp_changeQ r hr hs hh j x
  rw [abs_le] at ht
  have hk := up_nearQ c r j x
  change |energy _ - (base P * energy x -
    alpha P * energy (resp (p := p) (slots d I.T j) x))| ≤ _ at hk
  rw [abs_le] at hk ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left ht.1 c.coeff,
    mul_le_mul_of_nonneg_left ht.2 c.coeff]

theorem up_deltaQ (hn : p.n = 2*2^d) (c : Scalars P s γ K L) (r : Cert d I s)
    (hr : Near d I h) (hs : 0 < s) (hh : 0 < h)
    (hd : 2*(K + alpha P * (2*s*h+h^2)) ≤ δ*g) (j : Fin p.n) :
    Delta (upperMatrix d I P j) (barM (upperMatrix d I P j.rev)) (δ*g) := by
  intro x
  have hx := up_idealQ c r hr hs hh j.rev (bar x)
  rw [exact_resp_rev hn,bar_energy,bar_energy] at hx
  rw [bar_mul,bar_energy,abs_le]
  rw [abs_le] at hx
  have hy := abs_le.mp (up_idealQ c r hr hs hh j x)
  constructor <;> linarith [mul_le_mul_of_nonneg_right hd (en_pos x)]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
