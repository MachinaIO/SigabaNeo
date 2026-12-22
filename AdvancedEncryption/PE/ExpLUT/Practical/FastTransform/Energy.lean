import PE.ExpLUT.Practical.FastTransform.Factors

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
theorem stack_nearQ (r : Cert d I s) (hr : Near d I h)
    (hs : 0 < s) (hh : 0 < h) (j : Fin p.n) (w : Spectrum p) :
    |energy (stacked (slots d I.T j) w j) - energy (stacked (exactBlock I.T d j) w j)| ≤
      (2*(s+1)*h+h^2)*energy (slice w j) := by
  rw [abs_sub_comm]
  have hb : energy (stacked (slots d I.T j) w j) ≤ (s+1)^2*energy (slice w j) :=
    stack_limit hs (resp_normQ r j) w j
  refine (en_change (a := h/(s+1)) (by positivity) hb ?_).trans ?_
  · unfold stacked
    rw [add_sub_add_right_eq_sub,show (h/(s+1))^2*((s+1)^2*energy (slice w j)) =
      h^2*energy (slice w j) by field_simp,slice_en]
    have he := hr j (upperV w j)
    rw [show ∀ x y : CV p.tau, energy (x-y) = energy (y-x) by
      intro x y; simp [energy,norm_sub_rev]]
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (en_pos _)) (sq_nonneg _))
  · exact le_of_eq (by field_simp)

theorem bottom_nearQ (c : Scalars P s γ K L) (j : Fin p.n) (w : Spectrum p) :
    let v := resp (p := p) (slots d I.T j) (upperV w j)
    let y := lowerV w j
    |energy (lowerPull d I P w j) - alpha P * energy v -
      (pre P * energy y - variance P.gadgetStd * energy (v+y))| ≤
      2*L*(energy v + energy y) := by
  intro v y
  simp only [energy,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Pi.add_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => lower_err c (v k) (y k))

theorem slice_modelQ (c : Scalars P s γ K L) (r : Cert d I s)
    (w : Spectrum p) (j : Fin p.n) :
    |energy (slice (slotAdj d I P w) j) -
      (pre P*energy (slice w j) - variance P.gadgetStd*energy (stacked (slots d I.T j) w j))| ≤
      localCost s K L*energy (slice w j) := by
  let x := upperV w j
  let y := lowerV w j
  let v := resp (p := p) (slots d I.T j) x
  have hr : energy v ≤ s^2 * energy x := r.spectrum j x
  have hb := abs_le.mp (bottom_nearQ (I := I) (d := d) c j w)
  change - (2*L*(energy v + energy y)) ≤ energy (lowerPull d I P w j) - alpha P * energy v -
      (pre P * energy y - variance P.gadgetStd * energy (v+y)) ∧
      energy (lowerPull d I P w j) - alpha P * energy v -
      (pre P * energy y - variance P.gadgetStd * energy (v+y)) ≤ _ at hb
  have ht := up_nearQ c r j x
  change |energy (upperMatrix d I P j *ᵥ x) - (base P * energy x-alpha P*energy v)| ≤ _ at ht
  rw [slice_en,slice_en]
  change |energy (upperMatrix d I P j *ᵥ x) + energy (lowerPull d I P w j) -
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

theorem back_boundQ (c : Scalars P s γ K L) (r : Cert d I s)
    (hb : pre P + localCost s K L ≤ b) (w : Spectrum p) :
    es (slotAdj d I P w) ≤ b*es w := by
  rw [es_freq,es_freq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change energy (slice (slotAdj d I P w) j) ≤ b*energy (slice w j)
  linarith [(abs_le.mp (slice_modelQ c r w j)).2,mul_le_mul_of_nonneg_right hb (en_pos (slice w j)),
    mul_nonneg (variance_pos P.gadgetPos).le (en_pos (stacked (slots d I.T j) w j))]

theorem back_subQ (d : ℕ) (I : Input p) (P : Profile p) (u v : Spectrum p) :
    slotAdj d I P (u-v) = slotAdj d I P u - slotAdj d I P v := by
  funext a j
  cases a <;> simp [slotAdj,upperPull,lowerPull,left,mul_sub,Finset.sum_sub_distrib,sub_add_sub_comm]

theorem ideal_backQ (hn : p.n = 2*2^d) (c : Scalars P s γ K L) (r : Cert d I s)
    (hr : Near d I h) (hs : 0 < s) (hh : 0 < h)
    (y : Coordinate p → ℝ) :
    let w := ftRows (idealRoots p d) y
    |es (slotAdj d I P w) -
      p.n*quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) y| ≤
    modelCost P s K L h * (p.n*(y ⬝ᵥ y)) := by
  intro w
  rw [← cov_eq,cov_quad,mul_sub,mul_left_comm (p.n:ℝ) (pre P),← exact_rows hn,
    mul_left_comm (p.n:ℝ) (variance P.gadgetStd),← stack_energy hn]
  change |es (slotAdj d I P w) - (pre P*es w - variance P.gadgetStd *
    (∑ j, energy (stacked (exactBlock I.T d j) w j)))| ≤ modelCost P s K L h * es w
  rw [es_freq,es_freq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (abs_sub_le _ _ _).trans ((add_le_add (slice_modelQ c r w j) ?_).trans
    (show _ + variance P.gadgetStd*((2*(s+1)*h+h^2)*energy (slice w j)) ≤
      modelCost P s K L h * energy (slice w j) from le_of_eq
        (by unfold modelCost;ring)))
  unfold slice
  rw [sub_sub_sub_cancel_left, ← mul_sub,abs_mul,abs_of_pos (variance_pos P.gadgetPos),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (stack_nearQ r hr hs hh j w) (variance_pos P.gadgetPos).le

theorem forward_energyQ (c : Scalars P s γ K L) (r : Cert d I s)
    (hb : pre P + localCost s K L ≤ b) (hp : 0 < b) (w : Spectrum p) :
    es (blockMap d I P w) ≤ b*es w := by
  have hx := weighted_pair (slotAdj d I P (blockMap d I P w)) w b hp.le
  rw [← blocks_dotQ,self_pair] at hx
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hx,back_boundQ c r hb (blockMap d I P w)]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
