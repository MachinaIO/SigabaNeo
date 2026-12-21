import PE.ExpLUT.Practical.Source.Factors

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

variable {R H M : ℝ}

theorem complex_limit {n : ℕ} (v : CV n) :
    (∑ i, ‖v i‖)^2 ≤ n * energy v := by
  simpa [energy] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
    (fun i => ‖v i‖)

theorem general_cap (c : Scalars P s γ K L) (r : Check P I.T s U)
    (u : Caps P s K R H M) (a : SpectralSampler.Row p) (j : Fin p.n) :
    blockLoss I P a j ≤ M := by
  cases a with
  | inr k => simpa only [blockLoss,Complex.norm_real,Real.norm_eq_abs] using u.low
  | inl i =>
    let x := unitVec i
    have hx : energy x = 1 := en_single _
    have hr : energy (upMatrix I P j *ᵥ x) ≤ base P + K := by
      have he := (abs_le.mp (up_near c r j x)).2
      rw [hx] at he
      linarith [mul_nonneg c.coeff (en_pos (resp (p := p) (block I P j) x))]
    have hh : ∑ k, ‖coeff I P j i k‖ ≤ R := by
      have he := (complex_limit (upMatrix I P j *ᵥ x)).trans
        ((mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans u.row)
      simpa [x,unitVec,mulVec_single_one,Matrix.col_apply,upMatrix] using le_of_sq_le_sq he u.rp
    have hs : energy (resp (p := p) (block I P j) x) ≤ s^2 := by
      simpa only [hx,mul_one] using (show energy (resp (p := p) (block I P j) x) ≤ s^2*energy x
        from r.spectrum j x)
    have hy : (∑ k, ‖block I P j k i‖) ≤ H := by
      have he := (complex_limit (resp (p := p) (block I P j) x)).trans
        ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans u.trap)
      simpa [resp,x,unitVec,Pi.single_apply,mul_ite] using le_of_sq_le_sq he u.hp
    have hn : 0 ≤ whiteLoss P := by unfold whiteLoss LDL.ulp; positivity
    simp only [blockLoss,mulLoss,Complex.norm_real,Real.norm_eq_abs, Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]
    refine le_trans ?_ u.high
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy hn)) (abs_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hn))

theorem stack_limit {V : Coefs p} (hs : 0 < s)
    (hV : ∀ x, energy (resp (p := p) V x) ≤ s^2*energy x)
    (w : Spectrum p) (j : Fin p.n) :
    energy (stacked V w j) ≤ (s+1)^2*energy (slice w j) := by
  let x := upperV w j
  let y := lowerV w j
  have hu := mul_le_mul_of_nonneg_left (hV x) (show 0 ≤ 1+s⁻¹ by positivity)
  rw [show (1+s⁻¹)*(s^2*energy x) = (s^2+s)*energy x by field_simp] at hu
  have hk := en_split (resp (p := p) V x) y (s⁻¹) (by positivity)
  rw [inv_inv] at hk
  rw [slice_en]
  change energy (resp (p := p) V x+y) ≤ (s+1)^2*(energy x+energy y)
  linarith [mul_nonneg hs.le (en_pos x),en_pos x,mul_nonneg hs.le (en_pos y),
    mul_nonneg (sq_nonneg s) (en_pos y)]

theorem stack_near (r : Check P I.T s U) (hr : Embedded P I.T d h)
    (hs : 0 < s) (hh : 0 < h) (j : Fin p.n) (w : Spectrum p) :
    |energy (stacked (block I P j) w j) - energy (stacked (exactBlock I.T d j) w j)| ≤
      (2*(s+1)*h+h^2)*energy (slice w j) := by
  rw [abs_sub_comm]
  have hb : energy (stacked (block I P j) w j) ≤ (s+1)^2*energy (slice w j) :=
    stack_limit hs (resp_norm r j) w j
  refine (en_change (a := h/(s+1)) (by positivity) hb ?_).trans ?_
  · unfold stacked
    rw [add_sub_add_right_eq_sub,show (h/(s+1))^2*((s+1)^2*energy (slice w j)) =
      h^2*energy (slice w j) by field_simp,slice_en]
    have he := hr j (upperV w j)
    rw [show ∀ x y : CV p.tau, energy (x-y) = energy (y-x) by
      intro x y; simp [energy,norm_sub_rev]]
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (en_pos _)) (sq_nonneg _))
  · exact le_of_eq (by field_simp)

theorem general_op (hn : p.n = 2*2^d) (r : Check P I.T s U)
    (hr : Embedded P I.T d h) (hs : 0 < s) (hh : 0 < h)
    (y : Coordinate p → ℝ) :
    ((operator I.T)ᵀ *ᵥ y) ⬝ᵥ ((operator I.T)ᵀ *ᵥ y) ≤ (1+(s+h+1)^2)*(y ⬝ᵥ y) := by
  have hp : 0 < (p.n:ℝ) := by rw [hn]; positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← stack_energy hn,mul_left_comm,← exact_rows hn,es_freq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (stack_limit (add_pos hs hh) (exact_bound r hr hs hh j) _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (en_pos _)

end
end AdvancedEncryption.ExpLUT.Practical.Source
