import PE.ExpLUT.Practical.Source.GeneralModel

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

def bIdeal (T : Trap p) (P : Profile p) (d : ℕ) (w : Spectrum p) (j : Fin p.n) (k : Fin p.tau) :=
  (bottomRoot P:ℂ) * lowerV w j k +
  (SpectralSampler.cross P:ℂ) * resp (p := p) (exactBlock T d j) (upperV w j) k

theorem bottom_gap (hr : Embedded P I.T d h) (w : Spectrum p) (j : Fin p.n) :
    energy (bot I P w j - bIdeal I.T P d w j) ≤
    (SpectralSampler.cross P)^2 * (h^2*energy (upperV w j)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr j (upperV w j)) (sq_nonneg _))
  rw [energy,energy,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  change ‖_ + (SpectralSampler.cross P:ℂ) * resp (p := p) (viewed P I.T j) (upperV w j) k -
    ((bottomRoot P:ℂ)*lowerV w j k + _ )‖^2 ≤ _
  unfold lowerV
  simp only [Pi.sub_apply,add_sub_add_left_eq_sub, ← mul_sub,norm_mul, Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,le_refl]

theorem rev_upper {w : Spectrum p} (hw : flip w = w) (j : Fin p.n) :
    upperV w j.rev = bar (upperV w j) := by
  funext i
  change w (.inl i) j.rev = conj (w (.inl i) j)
  conv_lhs => rw [← hw]
  simp [flip,reflect]

theorem rev_lower {w : Spectrum p} (hw : flip w = w) (j : Fin p.n) :
    lowerV w j.rev = bar (lowerV w j) := by
  funext i
  change w (.inr i) j.rev = conj (w (.inr i) j)
  conv_lhs => rw [← hw]
  simp [flip,reflect]

theorem bottom_flip (hn : p.n = 2*2^d) (hr : Embedded P I.T d h)
    {w : Spectrum p} (hw : flip w = w) (j : Fin p.n) :
    energy (bot I P w j - bar (bot I P w j.rev)) ≤
      4*(SpectralSampler.cross P)^2 * (h^2*energy (upperV w j)) := by
  have he : bar (bIdeal I.T P d w j.rev) = bIdeal I.T P d w j := by
    funext k; simp [bar,bIdeal,rev_lower hw,rev_upper hw,exact_pair hn,resp]
  have hx := bottom_gap hr w j.rev
  rw [rev_upper hw,bar_energy,← bar_energy (bot _ _ _ _ - _),
    show ∀ a b : CV p.tau, bar (a-b) = bar a - bar b by
      intro a b; funext k; simp [bar],he] at hx
  have h₁ := en_sub (bot I P w j - bIdeal I.T P d w j)
    (bar (bot I P w j.rev) - bIdeal I.T P d w j)
  rw [sub_sub_sub_cancel_right] at h₁
  linarith [bottom_gap hr w j]

structure Compare (P : Profile p) (s K L h g b δ : ℝ) : Prop where
  sp : 0 < s
  hp : 0 < h
  gp : 0 < g
  bp : 0 ≤ b
  dp : 0 ≤ δ
  floor : g ≤ base P - alpha P*s^2 - K
  ceil : base P + K ≤ b
  full : pre P + localCost s K L ≤ b
  gap : 2*(K + alpha P * (2*s*h+h^2)) ≤ δ*g

def flipCost (P : Profile p) (b h δ : ℝ) :=
  (p.mBar*δ)^2*b + 4*(SpectralSampler.cross P)^2*h^2

theorem factor_flip (hn : p.n = 2*2^d) (r : Check P I.T s U) (hr : Embedded P I.T d h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    {w : Spectrum p} (hw : flip w = w) (j : Fin p.n) :
    energy (slice (back I P w - flip (back I P w)) j) ≤
      flipCost P b h δ * energy (slice w j) := by
  have hu := up_tri c r hc.gp hc.floor hc.ceil
  have hx := factor_diff (hu j) (bar_tri (hu j.rev)) hc.dp
    (up_delta hn c r hr hc.sp hc.hp hc.gap j) (upperV w j)
  rw [bar_mul, ← rev_upper hw] at hx
  rw [slice_en,slice_en]
  change energy ((upMatrix I P j *ᵥ upperV w j) -
    bar (upMatrix I P j.rev *ᵥ upperV w j.rev)) +
    energy (bot I P w j - bar (bot I P w j.rev)) ≤ _
  refine (add_le_add hx (bottom_flip hn hr hw j)).trans ?_
  have hp : 0 ≤ flipCost P b h δ := by
    have := hc.bp; unfold flipCost; positivity
  exact le_trans (le_of_eq (show _ = flipCost P b h δ * energy (upperV w j) by unfold flipCost;ring))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (en_pos _)) hp)

theorem paired (hn : p.n = 2*2^d) (r : Check P I.T s U) (hr : Embedded P I.T d h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    {w : Spectrum p} (hw : flip w = w) :
    es (back I P w - flip (back I P w)) ≤ flipCost P b h δ * es w := by
  rw [es_freq,es_freq,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => factor_flip hn r hr c hc hw j

end
end AdvancedEncryption.ExpLUT.Practical.Source
