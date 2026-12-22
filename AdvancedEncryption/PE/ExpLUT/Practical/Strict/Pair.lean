import PE.ExpLUT.Practical.Strict.Tangent

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

theorem angle_diff (j : Fin calendar.n) :
    let x := idealRoots calendar 14 j first
    let y := idealRoots calendar 14 j second
    8192 * (Real.sqrt 2/2) =
      ((residualIndex j second:ℝ)-(residualIndex j first:ℝ)) * (conj x * y).im := by
  intro x y
  let u := Complex.exp (((Real.pi/4:ℝ):ℂ)*Complex.I)
  have hu : exactRoot 14 ^ 8192 = u := by
    rw [root_exp,← Complex.exp_nat_mul]
    unfold angle u; push_cast
    congr 1;ring
  have hx : y = x * u^(2*j.val+1) := by
    have e (i : Fin calendar.n) : idealRoots calendar 14 j i = exactRoot 14^((2*j.val+1)*i.val) := by
      rw [factor_root (by rfl),← pow_mul,← pow_mul,← pow_add]
      congr 1;ring
    unfold x y
    rw [e,e,← hu,← pow_mul,← pow_add]
    congr 1
    change _*10240 = _*2048 + _
    ring
  have hx' : ‖x‖ = 1 := by simp [x,idealRoots,norm_pow,unit_root]
  have h₀ : u^2 = Complex.I := by
    unfold u
    rw [← Complex.exp_nat_mul,show ((2:ℕ):ℂ) * (((Real.pi/4:ℝ):ℂ)*Complex.I) =
      ((Real.pi:ℂ)/2)*Complex.I by push_cast; ring]
    simp
  have h₁ : u.re = Real.sqrt 2/2 ∧ u.im = Real.sqrt 2/2 := by
    unfold u
    rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_four,Real.cos_pi_div_four]
    exact ⟨rfl,rfl⟩
  rw [hx,← mul_assoc,unimodular x hx',one_mul,pow_succ,pow_mul,h₀,
    pow_eq_pow_mod j.val (by norm_num : Complex.I^4=1)]
  have ha : residualIndex j first = (2*(j.val%4)+1)*2048 := by
    unfold residualIndex
    change (2*j.val+1)*2048%65536%16384 = _
    omega
  have hb : residualIndex j second = ((2*(j.val%4)+1)*10240)%16384 := by
    unfold residualIndex
    change (2*j.val+1)*10240%65536%16384 = _
    omega
  rw [ha,hb]
  have h : j.val%4 = 0 ∨ j.val%4 = 1 ∨ j.val%4 = 2 ∨ j.val%4 = 3 := by omega
  rcases h with e|e|e|e <;> rw [e] <;>
    norm_num [pow_succ,Complex.mul_im,Complex.mul_re,h₁.1,h₁.2]

theorem point_drift (j : Fin calendar.n) :
    ‖idealRoots calendar 14 j first + idealRoots calendar 14 j second‖^2 + 6/10^14 ≤
    ‖calendarProfile.roots j first + calendarProfile.roots j second‖^2 := by
  let x := idealRoots calendar 14 j first
  let y := idealRoots calendar 14 j second
  let a := residualIndex j first
  let b := residualIndex j second
  let v := calendarProfile.roots j first + calendarProfile.roots j second
  let w := tangent a x + tangent b y
  have hx : ‖x+y‖ ≤ 2 := (norm_add_le x y).trans (by simp [x,y,idealRoots,norm_pow,unit_root];norm_num)
  have hv : ‖v-w‖ ≤ 2*(16384*(29/10^20:ℝ)) := by
    unfold v w
    rw [add_sub_add_comm,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (root_tangent j first) (root_tangent j second))
  have h₀ : (conj (x+y)*(w-v)).re ≤ 2*(2*(16384*(29/10^20:ℝ))) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj,norm_sub_rev w]
    exact mul_le_mul hx hv (norm_nonneg _) (by norm_num)
  have h₁ : (conj (x+y)*(w-(x+y))).re = rate14 * (8192 * (Real.sqrt 2/2)) := by
    rw [angle_diff j]
    change _ = _ * (((b:ℝ)-(a:ℝ)) * (conj x*y).im)
    simp only [w,tangent,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.natCast_re,
      Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  have h₂ : ‖x+y‖^2 + 2*((conj (x+y)*(w-(x+y))).re - (conj (x+y)*(w-v)).re) ≤ ‖v‖^2 := by
    generalize x+y=z
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.sub_im,
      Complex.sub_re,Complex.conj_re,Complex.conj_im]
    nlinarith only [sq_nonneg (v.re-z.re),sq_nonneg (v.im-z.im)]
  refine le_trans ?_ h₂
  rw [h₁,rate14]
  have h₃ : (1.414:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [h₀,h₃]

def duplex (p : Params) (R : Fin p.n → Fin p.n → ℂ) (a b : Fin p.n) :=
  ∑ j, ‖R j a + R j b‖^2

theorem drift_cert :
    (2 + 6/10^14:ℝ) * calendar.n ≤ duplex calendar calendarProfile.roots first second := by
  have he := orthogonal (p := calendar) (d := 14) rfl first second
  rw [ite_eq_right (by decide : first ≠ second)] at he
  have h₀ (j : Fin calendar.n) (i : Fin calendar.n) : ‖idealRoots calendar 14 j i‖ = 1 := by
    simp [idealRoots,norm_pow,unit_root]
  have hz (x y : ℂ) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*(conj x*y).re := by
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re];ring
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun j _ => point_drift j)
  simp only [hz,h₀,Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum,he,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.zero_re]
  exact le_of_eq (by ring)

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict
