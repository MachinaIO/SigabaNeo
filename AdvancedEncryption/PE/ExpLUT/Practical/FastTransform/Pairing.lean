import PE.ExpLUT.Practical.FastTransform.Energy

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
theorem bottom_gapQ (hr : Near d I h) (w : Spectrum p) (j : Fin p.n) :
    energy (lowerPull d I P w j - bIdeal I.T P d w j) ≤
    (SpectralSampler.cross P)^2 * (h^2*energy (upperV w j)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr j (upperV w j)) (sq_nonneg _))
  rw [energy,energy,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  change ‖_ + (SpectralSampler.cross P:ℂ) * resp (p := p) (slots d I.T j) (upperV w j) k -
    ((bottomRoot P:ℂ)*lowerV w j k + _ )‖^2 ≤ _
  unfold lowerV
  simp only [Pi.sub_apply,add_sub_add_left_eq_sub, ← mul_sub,norm_mul, Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,le_refl]

theorem bottom_flipQ (hn : p.n = 2*2^d) (hr : Near d I h)
    {w : Spectrum p} (hw : Source.flip w = w) (j : Fin p.n) :
    energy (lowerPull d I P w j - bar (lowerPull d I P w j.rev)) ≤
      4*(SpectralSampler.cross P)^2 * (h^2*energy (upperV w j)) := by
  have he : bar (bIdeal I.T P d w j.rev) = bIdeal I.T P d w j := by
    funext k; simp [bar,bIdeal,rev_lower hw,rev_upper hw,exact_pair hn,resp]
  have hx := bottom_gapQ (P := P) hr w j.rev
  rw [rev_upper hw,bar_energy,← bar_energy (lowerPull _ _ _ _ _ - _),
    show ∀ a b : CV p.tau, bar (a-b) = bar a - bar b by
      intro a b; funext k; simp [bar],he] at hx
  have h₁ := en_sub (lowerPull d I P w j - bIdeal I.T P d w j)
    (bar (lowerPull d I P w j.rev) - bIdeal I.T P d w j)
  rw [sub_sub_sub_cancel_right] at h₁
  linarith [bottom_gapQ (P := P) hr w j]

theorem factor_flipQ (hn : p.n = 2*2^d) (r : Cert d I s) (hr : Near d I h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    {w : Spectrum p} (hw : Source.flip w = w) (j : Fin p.n) :
    energy (slice (slotAdj d I P w - Source.flip (slotAdj d I P w)) j) ≤
      flipCost P b h δ * energy (slice w j) := by
  have hu := up_triQ c r hc.gp hc.floor hc.ceil
  have hx := factor_diff (hu j) (bar_tri (hu j.rev)) hc.dp
    (up_deltaQ hn c r hr hc.sp hc.hp hc.gap j) (upperV w j)
  rw [bar_mul, ← rev_upper hw] at hx
  rw [slice_en,slice_en]
  change energy ((upperMatrix d I P j *ᵥ upperV w j) -
    bar (upperMatrix d I P j.rev *ᵥ upperV w j.rev)) +
    energy (lowerPull d I P w j - bar (lowerPull d I P w j.rev)) ≤ _
  refine (add_le_add hx (bottom_flipQ (P := P) hn hr hw j)).trans ?_
  have hp : 0 ≤ flipCost P b h δ := by
    have := hc.bp; unfold flipCost; positivity
  exact le_trans (le_of_eq (show _ = flipCost P b h δ * energy (upperV w j) by unfold flipCost;ring))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (en_pos _)) hp)

theorem pairedQ (hn : p.n = 2*2^d) (r : Cert d I s) (hr : Near d I h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    {w : Spectrum p} (hw : Source.flip w = w) :
    es (slotAdj d I P w - Source.flip (slotAdj d I P w)) ≤ flipCost P b h δ * es w := by
  rw [es_freq,es_freq,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => factor_flipQ hn r hr c hc hw j

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
