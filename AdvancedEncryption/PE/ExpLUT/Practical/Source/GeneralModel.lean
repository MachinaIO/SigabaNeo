import PE.ExpLUT.Practical.Source.GeneralOnline

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

theorem lower_err (c : Scalars P s γ K L) (v w : ℂ) :
    |‖(bottomRoot P:ℂ)*w+(SpectralSampler.cross P:ℂ)*v‖^2 - alpha P*‖v‖^2 -
      (pre P*‖w‖^2 - variance P.gadgetStd*‖v+w‖^2)| ≤ 2*L*(‖v‖^2+‖w‖^2) := by
  have a := abs_le.mp (bottom_error c v.re w.re)
  have z := abs_le.mp (bottom_error c v.im w.im)
  simp only [abs_le,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,sub_zero]
  constructor <;> linarith

theorem bottom_near (c : Scalars P s γ K L) (j : Fin p.n) (w : Spectrum p) :
    let v := resp (p := p) (block I P j) (upperV w j)
    let y := lowerV w j
    |energy (bot I P w j) - alpha P * energy v -
      (pre P * energy y - variance P.gadgetStd * energy (v+y))| ≤
      2*L*(energy v + energy y) := by
  intro v y
  simp only [energy,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Pi.add_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => lower_err c (v k) (y k))

theorem slice_model (c : Scalars P s γ K L) (r : Check P I.T s U)
    (w : Spectrum p) (j : Fin p.n) :
    |energy (slice (back I P w) j) -
      (pre P*energy (slice w j) - variance P.gadgetStd*energy (stacked (block I P j) w j))| ≤
      localCost s K L*energy (slice w j) := by
  let x := upperV w j
  let y := lowerV w j
  let v := resp (p := p) (block I P j) x
  have hr : energy v ≤ s^2 * energy x := r.spectrum j x
  have hb := abs_le.mp (bottom_near (I := I) c j w)
  change - (2*L*(energy v + energy y)) ≤ energy (bot I P w j) - alpha P * energy v -
      (pre P * energy y - variance P.gadgetStd * energy (v+y)) ∧
      energy (bot I P w j) - alpha P * energy v -
      (pre P * energy y - variance P.gadgetStd * energy (v+y)) ≤ _ at hb
  have ht := up_near c r j x
  change |energy (upMatrix I P j *ᵥ x) - (base P * energy x-alpha P*energy v)| ≤ _ at ht
  rw [slice_en,slice_en]
  change |energy (upMatrix I P j *ᵥ x) + energy (bot I P w j) -
    (pre P*(energy x+energy y)-variance P.gadgetStd*energy (v+y))| ≤
    localCost s K L*(energy x+energy y)
  have hs : |(base P - pre P)*energy x| ≤ L*energy x := by
    rw [abs_mul,abs_of_nonneg (en_pos _)]
    exact mul_le_mul_of_nonneg_right c.b (en_pos _)
  unfold localCost
  rw [abs_le] at hs ht ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hr c.lp,
    mul_nonneg c.lp (en_pos x),mul_nonneg c.kp (en_pos y),
    mul_nonneg (mul_nonneg c.lp (sq_nonneg s)) (en_pos y)]

theorem back_bound (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hb : pre P + localCost s K L ≤ b) (w : Spectrum p) :
    es (back I P w) ≤ b*es w := by
  rw [es_freq,es_freq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change energy (slice (back I P w) j) ≤ b*energy (slice w j)
  linarith [(abs_le.mp (slice_model c r w j)).2,mul_le_mul_of_nonneg_right hb (en_pos (slice w j)),
    mul_nonneg (variance_pos P.gadgetPos).le (en_pos (stacked (block I P j) w j))]

theorem back_sub (I : Input p) (P : Profile p) (u v : Spectrum p) :
    back I P (u-v) = back I P u - back I P v := by
  funext a j
  cases a <;> simp [back,top,bot,left,mul_sub,Finset.sum_sub_distrib,sub_add_sub_comm]

def modelCost (P : Profile p) (s K L h : ℝ) :=
  localCost s K L + variance P.gadgetStd*(2*(s+1)*h+h^2)

theorem ideal_back (hn : p.n = 2*2^d) (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hr : Embedded P I.T d h) (hs : 0 < s) (hh : 0 < h)
    (y : Coordinate p → ℝ) :
    let w := ftRows (idealRoots p d) y
    |es (back I P w) -
      p.n*quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) y| ≤
    modelCost P s K L h * (p.n*(y ⬝ᵥ y)) := by
  intro w
  rw [← cov_eq,cov_quad,mul_sub,mul_left_comm (p.n:ℝ) (pre P),← exact_rows hn,
    mul_left_comm (p.n:ℝ) (variance P.gadgetStd),← stack_energy hn]
  change |es (back I P w) - (pre P*es w - variance P.gadgetStd *
    (∑ j, energy (stacked (exactBlock I.T d j) w j)))| ≤ modelCost P s K L h * es w
  rw [es_freq,es_freq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (abs_sub_le _ _ _).trans ((add_le_add (slice_model c r w j) ?_).trans
    (show _ + variance P.gadgetStd*((2*(s+1)*h+h^2)*energy (slice w j)) ≤
      modelCost P s K L h * energy (slice w j) from le_of_eq
        (by unfold modelCost;ring)))
  unfold slice
  rw [sub_sub_sub_cancel_left, ← mul_sub,abs_mul,abs_of_pos (variance_pos P.gadgetPos),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (stack_near r hr hs hh j w) (variance_pos P.gadgetPos).le

end
end AdvancedEncryption.ExpLUT.Practical.Source
