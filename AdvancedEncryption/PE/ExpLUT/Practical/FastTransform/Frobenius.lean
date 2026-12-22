import PE.ExpLUT.Practical.FastTransform.Projected

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

abbrev CalendarScalars (P : Profile p) := Scalars P 21000.001 (10^15) 1240 (1/10^10)

abbrev CalendarCompare (P : Profile p) :=
  Compare P 21000.001 1240 (1/10^10) (492/10^9) 6100000000000000 161300000000000000 (24/10^10)

def fastCov (I : Input p) (P : Profile p) :=
  Stability.shape (perUnit (linearMapQ 14 I P)) (variance P.roundingStd) (variance grid)

theorem fastCov_eq (I : Input p) (P : Profile p) (z : Coordinate p → ℝ) :
    quad (fastCov I P) z - quad (target I P) z =
      ((linearMapQ 14 I P)ᵀ *ᵥ z) ⬝ᵥ ((linearMapQ 14 I P)ᵀ *ᵥ z) -
      quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) z := by
  rw [fastCov,shape_quad,target,cov_quad,perUnit,transpose_smul,smul_mulVec,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,← cov_eq,cov_quad]
  have e (a : ℝ) : variance grid * ((grid:ℝ)⁻¹ * ((grid:ℝ)⁻¹ * a)) = a := by
    have hg : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
    unfold variance; field_simp
  rw [e]
  unfold pre;ring

theorem residual_centered (a : Plan p 14 (147/10^15)) (hm : p.mBar = 265)
    (r : Cert 14 I 21000.001) (hr : Near 14 I (492/10^9))
    (c : CalendarScalars P) (hc : CalendarCompare P)
    (hx : |SpectralSampler.cross P| ≤ 1) (hb : |pre P| ≤ 161300000000000000)
    (z : Coordinate p → ℝ) (hz : z ⬝ᵥ z = 1) :
    |quad (fastCov I P) z - quad (target I P) z| ≤
      68000 + |variance P.gadgetStd*(zEnergy I.T z - zIdeal I.T z)|/p.n := by
  let w := ftRows (S p 14) z
  let x := slotAdj 14 I P w
  let V := quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) z
  have hn : (p.n:ℝ) = 32768 := by exact_mod_cast (show p.n = 32768 from a.length)
  have h₀ : (p.n:ℝ)*V = pre P*p.n - variance P.gadgetStd*zIdeal I.T z := by
    unfold V
    rw [← cov_eq,cov_quad,hz,mul_one,mul_sub,mul_comm _ (pre P),
      mul_left_comm (p.n:ℝ) (variance P.gadgetStd),← stack_energy a.size]
    rfl
  have h₁ : |whiteAdj (pf P 14) x ⬝ᵥ whiteAdj (pf P 14) x - p.n*es x| ≤ 41350*(p.n:ℝ)^2 := by
    refine (proj_cost a r hr c hc z hz).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    norm_num [radialCost,radialError,flipCost,hm]
    linarith only [hh]
  have h₂ : |pre P*(es w-p.n)| ≤ 25010*p.n := by
    have h := rows_radial a z
    rw [hz,mul_one] at h
    rw [abs_mul]
    refine (mul_le_mul hb h (abs_nonneg _) (by norm_num)).trans ?_
    rw [hn]; norm_num [radialError]
  have h₃ : |es x - (pre P*es w - variance P.gadgetStd*zEnergy I.T z)| ≤ 1241*p.n := by
    refine (approx_weight c r w).trans ?_
    have h := (abs_le.mp (rows_radial a z)).2
    rw [hz,mul_one] at h
    change es w - _ ≤ _ at h
    unfold localCost
    unfold radialError at h
    linarith only [h,hn]
  rw [fastCov_eq]
  apply (mul_le_mul_iff_right₀ (by rw [hn];norm_num : 0 < (p.n:ℝ)^2)).mp
  rw [scaled_diffQ]
  change |whiteAdj (pf P 14) x ⬝ᵥ whiteAdj (pf P 14) x - p.n*(p.n*V)| ≤ _
  rw [h₀,hn]
  have h₄ := abs_le.mp (le_refl |variance P.gadgetStd*(zEnergy I.T z - zIdeal I.T z)|)
  rw [hn] at h₁ h₂ h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem sum_residual (a : Plan p 14 (147/10^15)) (hm : p.mBar = 265) (hk : p.tau = 30)
    (r : Cert 14 I 21000.001) (hr : Near 14 I (492/10^9))
    (c : CalendarScalars P) (hc : CalendarCompare P)
    (hx : |SpectralSampler.cross P| ≤ 1) (hb : |pre P| ≤ 161300000000000000)
    (hg : variance P.gadgetStd ≤ 352000000) (hu : rawEnergy I.T ≤ 116000^2) :
    Frobenius (fastCov I P) (target I P) 78050000 (30/10^15) := by
  intro V v
  have hn : (p.n:ℝ) = 32768 := by exact_mod_cast (show p.n = 32768 from a.length)
  let B := (1.26:ℝ) * 352000000^2 * (4*21002^2*32768) / 32768^2
  have he (i) : (quad (fastCov I P) (V i) - quad (target I P) (V i))^2 ≤
      4.847*68000^2 + B*residualSum I.T (V i) := by
    let t := variance P.gadgetStd*(zEnergy I.T (V i) - zIdeal I.T (V i))
    have hh := residual_centered a hm r hr c hc hx hb (V i) (v.unit i)
    rw [hn] at hh
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans ?_
    have hl : |t|^2 ≤ 352000000^2*(4*21002^2*32768*residualSum I.T (V i)) := by
      rw [sq_abs]
      unfold t;rw [mul_pow]
      have h₀ := ideal_weight a r hr (V i) (v.unit i)
      rw [hn] at h₀
      exact mul_le_mul (pow_le_pow_left₀ (variance_pos P.gadgetPos).le hg _)
        h₀ (sq_nonneg _) (sq_nonneg _)
    change (68000 + |t|/32768)^2 ≤ _
    unfold B
    linarith only [hl,sq_nonneg (0.26*|t|/32768-68000)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (system_bound v a hm hk hu r)
    (by norm_num [B] : 0 ≤ B))).trans ?_
  norm_num [B,Coordinate,Params.mB,hm,hk,hn]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
