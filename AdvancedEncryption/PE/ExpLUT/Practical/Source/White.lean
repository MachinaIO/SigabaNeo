import PE.ExpLUT.Practical.Source.Residual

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

/-! Control the two transform stages in joint energy. In particular there
is no row one-norm multiplier on the pre-block quantization errors. -/

theorem weighted_pair (w x : Spectrum p) (v : ℝ) (hv : 0 ≤ v) :
    2*v*pairSum w x ≤ es w + v^2*es x := by
  rw [pairSum,es_freq,es_freq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [energy,energy,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have he := Complex.re_le_norm (conj (w a j)*x a j)
  rw [norm_mul,Complex.norm_conj] at he
  linarith [mul_le_mul_of_nonneg_left he hv,sq_nonneg (‖w a j‖-v*‖x a j‖)]

theorem self_pair (x : Spectrum p) : pairSum x x = es x := by
  rw [pairSum,es_freq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem forward_energy (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hb : pre P + localCost s K L ≤ b) (hp : 0 < b) (w : Spectrum p) :
    es (blocks I P w) ≤ b*es w := by
  have hx := weighted_pair (back I P (blocks I P w)) w b hp.le
  rw [← blocks_dot,self_pair] at hx
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hx,back_bound c r hb (blocks I P w)]

theorem inverse_all (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (w : Spectrum p) :
    p.n*(inverse P w ⬝ᵥ inverse P w) ≤ 1.004*es w := by
  let x := inverse P w
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  have he := weighted_pair (pull P x) w (p.n:ℝ)⁻¹ (by positivity)
  rw [← inverse_dot,inv_pow] at he
  have h₁ : p.n*es (pull P x) ≤ 1.003*(x ⬝ᵥ x) := by
    rw [es,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [energy,Finset.mul_sum]
    exact pull_row ht hs hp hu x a
  change 2*(p.n:ℝ)⁻¹*(x ⬝ᵥ x) ≤ _ at he
  field_simp at he
  change p.n*(x ⬝ᵥ x) ≤ _
  linarith [mul_le_mul_of_nonneg_left h₁ hn.le,es_pos w]

theorem round_tight (f : ℕ) (x : ℂ) :
    ‖LDL.roundC f x - x‖ ≤ 1.415*LDL.ulp f := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) (quantize_error f x.re) 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) (quantize_error f x.im) 2
  rw [sq_abs] at hx hy
  apply le_of_sq_le_sq _ (by unfold LDL.ulp; positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [LDL.roundC,Complex.sub_re,Complex.sub_im,LDL.ulp]
  linarith [sq_nonneg ((2:ℝ)⁻¹^f)]

def whiteCap (P : Profile p) := p.n*(1.415*LDL.ulp (bits P))
def blockCap (P : Profile p) := 2*LDL.ulp (bits P) +
  p.tau*(4*LDL.ulp (bits P))*|SpectralSampler.cross P|+p.mBar*(4*LDL.ulp (bits P))

theorem round_white (P : Profile p) (hg : P.grid = 48) (hc : P.seedCut = radius)
    {z : Seed p → ℤ} (hz : z ∈ good (Seed p)) (a : SpectralSampler.Row p) (j : Fin p.n) :
    ‖white P (residues P z) a j - forward P (input z) a j‖ ≤ whiteCap P := by
  simp only [white, SpectralSampler.embed, decoded_input P hg hc hz, forward, LinearMap.coe_mk,
    AddHom.coe_mk, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => round_tight _ _).trans ?_)
  simp [whiteCap]

theorem raw_products (P : Profile p) {n : ℕ} (v x : CV n) :
    ‖(∑ i, LDL.times (bits P) (v i) (x i)) - ∑ i, v i*x i‖ ≤ n*(4*LDL.ulp (bits P)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    times_err (bits P) (v i) (x i)).trans ?_)
  simp

theorem round_block (I : Input p) (P : Profile p) (z : Seeds P) (a : SpectralSampler.Row p) (j : Fin p.n) :
    ‖transformed I P z a j - blocks I P (white P z) a j‖ ≤ blockCap P := by
  cases a with
  | inr k =>
    refine (round_err _ _).trans ?_
    unfold blockCap LDL.ulp
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  | inl i =>
    simp only [transformed,blocks,LinearMap.coe_mk,AddHom.coe_mk,blockCap,add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (raw_products P (coeff I P j i) (fun k => white P z (.inl k) j)))
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (round_err _ _) ?_)
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (raw_products P (fun k => block I P j k i)
      (fun k => white P z (.inr k) j)) (abs_nonneg _)

theorem es_bound {u v : Spectrum p} {M : ℝ} (hm : ∀ a j, ‖u a j-v a j‖ ≤ M) :
    es (u-v) ≤ p.n*(p.mB*M^2) := by
  rw [es_freq]
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hm a j) 2).trans ?_
  simp [SpectralSampler.Row,Params.mB]

end
end AdvancedEncryption.ExpLUT.Practical.Source
