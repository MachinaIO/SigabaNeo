import PE.ExpLUT.Practical.FastTransform.Directional

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}
variable {V : ι → ι → ℝ} {D : ℝ}

theorem axis_nonneg (Q R : Matrix ι ι ℝ) (N : ℕ) (v : ι → ℝ) (x : ι → ℤ) :
    0 ≤ axisScore Q R N v x := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem axis_one (v₀ : Ortho V) (ax : Axes Q R V) (hn : 1000 ≤ (N:ℝ)^2) (hp : Q.PosDef) (hr : R.PosDef) (hg : Floor R N)
    (h : Nearby u Q R N) (hu : u.d ≤ 1/1001) (z : ι → ℤ) :
    gain Q R (realVec z) ≤ 0.1251*(∑ i, axisScore Q R N (V i) z) := by
  let x := realVec z
  let a := (Q-R) *ᵥ Q⁻¹ *ᵥ x
  let v := Source.displacement Q R x
  have he : (Q⁻¹ + R⁻¹) *ᵥ v = (1/2:ℝ) • (R⁻¹ *ᵥ a) := by
    change precisionSum Q R *ᵥ (precisionSum Q R)⁻¹ *ᵥ _ = _
    rw [inv_apply (show (precisionSum Q R).PosDef from hp.inv.add hr.inv),linearDiff]
    unfold a
    rw [sub_mulVec,sub_mulVec,inv_apply hp,mulVec_sub,inv_cancel hr]
  have ha : quad R⁻¹ a ≤ ∑ i, axisScore Q R N (V i) z := by
    have he := inverse_bound hr hg a
    apply (mul_le_mul_iff_right₀ (show 0 < (N:ℝ)^2 by linarith)).mp
    refine he.trans (le_of_eq ?_)
    unfold a
    rw [axes_energy v₀ ax hp hr,Finset.mul_sum]
    have hn' : (N:ℝ) ≠ 0 := by intro h;rw [h] at hn;norm_num at hn
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold axisScore directional diff x
    field_simp
  have h₁ := nonneg_quad hr.inv ((4:ℝ) • v - a)
  simp only [quad,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,adjoint hr.inv a v] at h₁
  have hen := congrArg (fun u => v ⬝ᵥ u) he
  simp only [add_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul] at hen
  have hb := precision_lower hp hr hg h hu v
  have hc := nonneg_quad hr.inv a
  change quad (Q⁻¹+R⁻¹) v ≤ _
  rw [quad,add_mulVec,dotProduct_add]
  unfold quad at ha hb hc
  linarith only [h₁,ha,hb,hc,hen]


theorem axis_point (v : Ortho V) (ax : Axes Q R V) (hn : 1000 ≤ (N:ℝ)^2) (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (h : Nearby u Q R N) (hu : u.d ≤ 1/1001) (x y : ι → ℤ) :
    2*(weight Q x * weight R y) ≤ mixed Q R x y + mixed Q R x (-y) +
      ENNReal.ofReal (0.1251) *
        (axisWeight Q R N V x * weight R y + weight Q x * axisWeight R Q N V y) := by
  have sx (Q R : Matrix ι ι ℝ) (z : ι → ℤ) : 0 ≤ ∑ i, axisScore Q R N (V i) z :=
    Finset.sum_nonneg fun _ _ => axis_nonneg _ _ _ _ _
  have eq (Q R : Matrix ι ι ℝ) (z : ι → ℤ) :
      axisWeight Q R N V z = ENNReal.ofReal (∑ i,axisScore Q R N (V i) z) * weight Q z := by
    rw [axisWeight,ENNReal.tsum_mul_right,tsum_fintype,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => (show 0 ≤ axisScore Q R N (V i) z from axis_nonneg _ _ _ _ _))]
  have he : (gain Q R (realVec (x+y))+gain Q R (realVec (x+ -y)))/2 ≤
      0.1251*((∑ i,axisScore Q R N (V i) x)+(∑ i,axisScore R Q N (V i) y)) := by
    rw [show realVec (x+y) = realVec x+realVec y by ext;simp [realVec],
      show realVec (x+ -y) = realVec x-realVec y by ext;simp [realVec,sub_eq_add_neg]]
    have hh : (gain Q R (realVec x + realVec y)+gain Q R (realVec x-realVec y))/2 =
        gain Q R (realVec x) + gain Q R (realVec y) := by
      simp only [gain,Source.displacement,linearDiff,mulVec_add,mulVec_sub,smul_add,smul_sub,quad,
        add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
      ring
    rw [hh,mul_add,gain_symmetric (Q := Q) (R := R) (realVec y)]
    exact add_le_add (axis_one v ax hn hp hr hg h hu _) (axis_one v ax.symm hn hr hp hf h.symm hu _)
  have hs : (precisionSum Q R).PosDef := hp.inv.add hr.inv
  have ht := pair_extra (quad Q⁻¹ (realVec x) + quad R⁻¹ (realVec y)) _ _ _
    (nonneg_quad hs _) (nonneg_quad hs _) he
  rw [kernel_add,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sx _ _ _) (sx _ _ _)] at ht
  have hy : weight R (-y) = weight R y := by
    simp only [weight,show realVec (-y) = -realVec y by ext;simp [realVec],
      quad,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  rw [mixed,mixed,hy,eq,eq,weight,weight]
  refine ht.trans (add_le_add le_rfl (le_of_eq ?_))
  ring

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
