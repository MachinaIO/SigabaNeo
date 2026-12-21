import PE.ExpLUT.Practical.Source.Translation

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι] {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}

/-! On fibers x+y=z the products of two Gaussian weights and of their
geometric means have identical precision and different centers. Their
minimum exponents differ only to second order in the covariance gap. -/

theorem inv_cancel (hp : Q.PosDef) (x : ι → ℝ) : Q⁻¹ *ᵥ Q *ᵥ x = x := by
  rw [mulVec_mulVec,nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hp.isUnit),one_mulVec]

theorem difference_quad (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (h : Nearby u Q R N) (hd : 0 < u.d) (x : ι → ℝ) :
    quad Q⁻¹ ((R-Q) *ᵥ x) ≤ u.d^2*((N:ℝ)^2*(x ⬝ᵥ x)) := by
  let y := Q⁻¹ *ᵥ (R-Q) *ᵥ x
  have hy := hf y
  rw [quad,show Q *ᵥ y = _ from inv_apply hp ((R-Q) *ᵥ x)] at hy
  have h₁ := (abs_le.mp (h (u.d • x+y))).1
  have h₂ := (abs_le.mp (h (u.d • x-y))).2
  simp only [quad, mulVec_add, mulVec_sub, mulVec_smul,sub_dotProduct,add_dotProduct,dotProduct_sub,
    dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,adjoint hp x y,adjoint hr x y] at h₁ h₂
  have hx : quad Q⁻¹ ((R-Q) *ᵥ x) = y ⬝ᵥ (R-Q) *ᵥ x := dotProduct_comm _ _
  rw [hx,sub_mulVec,dotProduct_sub]
  rw [sub_mulVec,dotProduct_sub] at hy
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hy hd.le]

def precisionSum (Q R : Matrix ι ι ℝ) := Q⁻¹ + R⁻¹
def linearDiff (Q R : Matrix ι ι ℝ) (z : ι → ℝ) := (1/2:ℝ) • ((R⁻¹ - Q⁻¹) *ᵥ z)
def displacement (Q R : Matrix ι ι ℝ) (z : ι → ℝ) := (precisionSum Q R)⁻¹ *ᵥ linearDiff Q R z
def gain (Q R : Matrix ι ι ℝ) (z : ι → ℝ) := quad (precisionSum Q R) (displacement Q R z)
def midpoint (Q R : Matrix ι ι ℝ) (z : ι → ℝ) := quad (precisionSum Q R) z / 2


theorem precision_lower (hp : Q.PosDef) (hr : R.PosDef) (hg : Floor R N)
    (h : Nearby u Q R N) (hu : u.d ≤ 1/1001) (x : ι → ℝ) :
    0.999 * quad R⁻¹ x ≤ quad Q⁻¹ x := by
  let y := R⁻¹ *ᵥ x
  have he := nonneg_quad hp (y-Q⁻¹ *ᵥ x)
  rw [variation hp] at he
  have hy : quad R y = quad R⁻¹ x := by
    rw [quad,show R *ᵥ y = x from inv_apply hr x,dotProduct_comm]; rfl
  change 0 ≤ quad Q y - 2 * quad R⁻¹ x + _ at he
  linarith only [he,hy,(abs_le.mp (h y)).2,hg y,nonneg_quad hr y,
    mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg y))]

theorem gain_one (hp : Q.PosDef) (hr : R.PosDef) (hg : Floor R N)
    (h : Nearby u Q R N) (hd : 0 < u.d) (hu : u.d ≤ 1/1001) (x : ι → ℝ) :
    gain Q R x ≤ 0.1251*u.d^2*((N:ℝ)^2*((Q⁻¹ *ᵥ x) ⬝ᵥ (Q⁻¹ *ᵥ x))) := by
  let a := (Q-R) *ᵥ Q⁻¹ *ᵥ x
  let v := displacement Q R x
  have he : (Q⁻¹ + R⁻¹) *ᵥ v = (1/2:ℝ) • (R⁻¹ *ᵥ a) := by
    change precisionSum Q R *ᵥ (precisionSum Q R)⁻¹ *ᵥ _ = _
    rw [inv_apply (show (precisionSum Q R).PosDef from hp.inv.add hr.inv),linearDiff]
    unfold a
    rw [sub_mulVec,sub_mulVec,inv_apply hp,mulVec_sub,inv_cancel hr]
  have ha : quad R⁻¹ a ≤ u.d^2*((N:ℝ)^2*((Q⁻¹ *ᵥ x) ⬝ᵥ (Q⁻¹ *ᵥ x))) :=
    difference_quad hr hp hg h.symm hd _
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

theorem gain_symmetric (x : ι → ℝ) : gain Q R x = gain R Q x := by
  have he : precisionSum R Q = precisionSum Q R := add_comm _ _
  simp only [gain,displacement,he,linearDiff,← neg_sub Q⁻¹ R⁻¹,neg_mulVec,
    smul_neg,mulVec_neg,quad,neg_dotProduct,dotProduct_neg,neg_neg]

theorem gain_pair (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (h : Nearby u Q R N) (hd : 0 < u.d) (hu : u.d ≤ 1/1001) (x y : ι → ℝ) :
    (gain Q R (x+y) + gain Q R (x-y))/2 ≤ 0.1251*u.d^2*
      ((N:ℝ)^2*((Q⁻¹ *ᵥ x) ⬝ᵥ (Q⁻¹ *ᵥ x))+(N:ℝ)^2*((R⁻¹ *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ y))) := by
  have he : (gain Q R (x+y)+gain Q R (x-y))/2 = gain Q R x + gain Q R y := by
    simp only [gain,displacement,linearDiff,mulVec_add,mulVec_sub,smul_add,smul_sub,quad,
      add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
    ring
  rw [he,mul_add,gain_symmetric (Q := Q) (R := R) y]
  exact add_le_add (gain_one hp hr hg h hd hu _) (gain_one hr hp hf h.symm hd hu _)

theorem midpoint_fiber (hp : Q.PosDef) (hr : R.PosDef) (z x : ι → ℝ) :
    midpoint Q R x + midpoint Q R (z-x) =
    quad (precisionSum Q R) (x - (1/2:ℝ) • z) + quad (precisionSum Q R) z/4 := by
  have hh : (precisionSum Q R).PosDef := hp.inv.add hr.inv
  simp only [midpoint,quad,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,adjoint hh x z]
  ring

theorem gain_fiber (hp : Q.PosDef) (hr : R.PosDef) (z x : ι → ℝ) :
    quad Q⁻¹ x + quad R⁻¹ (z-x) + gain Q R z =
    quad (precisionSum Q R) (x - ((1/2:ℝ) • z + displacement Q R z)) +
      quad (precisionSum Q R) z/4 := by
  have hh : (precisionSum Q R).PosDef := hp.inv.add hr.inv
  rw [← sub_sub, displacement, variation hh, gain,displacement]
  have he : quad (precisionSum Q R) ((precisionSum Q R)⁻¹ *ᵥ linearDiff Q R z) =
      quad (precisionSum Q R)⁻¹ (linearDiff Q R z) := by
    rw [quad,inv_apply hh,dotProduct_comm];rfl
  rw [he]
  suffices quad Q⁻¹ x + quad R⁻¹ (z-x) =
      quad (precisionSum Q R) (x - (1/2:ℝ) • z) + quad (precisionSum Q R) z/4 -
      2 * (linearDiff Q R z ⬝ᵥ (x - (1/2:ℝ) • z)) by linarith
  rw [← midpoint_fiber hp hr,linearDiff,smul_dotProduct,smul_eq_mul,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,dotProduct_comm _ x,dotProduct_comm _ z]
  simp only [midpoint,precisionSum,quad,mulVec_sub,add_mulVec,sub_mulVec,sub_dotProduct,
    dotProduct_sub,dotProduct_add,adjoint hp.inv x z,adjoint hr.inv x z]
  ring

theorem precision_wide (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (hn : 1000 ≤ (N:ℝ)^2) : Wide (precisionSum Q R) := by
  intro i
  have aux {S : Matrix ι ι ℝ} (hs : S.PosDef) (h : Floor S N) : S⁻¹ i i ≤ 1/1000 := by
    have he := inverse_bound hs h (Pi.single i 1)
    simp [quad,dotProduct_single,single_dotProduct] at he
    linarith [mul_le_mul_of_nonneg_right hn (hs.inv.diag_pos (i := i)).le]
  exact ⟨(hp.inv.add hr.inv).diag_pos,by
    rw [precisionSum,Matrix.add_apply];linarith [aux hp hf,aux hr hg,Real.pi_gt_three]⟩

end
end AdvancedEncryption.ExpLUT.Practical.Source
