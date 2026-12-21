import PE.ExpLUT.Practical.Source.Rotation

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

def viewed (P : Profile p) (T : Trap p) (j : Fin p.n) : Coefs p :=
  fun k a => embed P (trapRow T a k) j

def rawEnergy (T : Trap p) :=
  ∑ k, ∑ a, (trapRow T a k ⬝ᵥ trapRow T a k)

/-- Two input checks. The second is the ordinary spectral bound on the
quantized direct embedding before assembly, elimination or sampling. -/
structure Check (P : Profile p) (T : Trap p) (s U : ℝ) : Prop where
  size : rawEnergy T ≤ U^2
  spectrum : ∀ j, LDL.SpectralBound (viewed P T j) s

variable {P : Profile p} {I : Input p} {s γ K L U e t h : ℝ} {d : ℕ}

theorem check_zero (P : Profile p) (s U : ℝ) : Check P 0 s U := by
  have h (a k) : trapRow (0 : Trap p) a k = 0 := by
    funext i
    change ((0 : ZMod p.q).valMinAbs:ℝ) = 0
    simp
  constructor
  · simpa [rawEnergy,h] using sq_nonneg U
  · intro j x
    have hx : ∀ k a, viewed P (0 : Trap p) j k a = 0 := by
      intro k a
      simp [viewed,embed,h,LDL.roundC,qzero]
      exact Or.inr rfl
    simp only [hx,map_zero,zero_mul, Finset.sum_const_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_nonneg (sq_nonneg _) (en_pos x)

theorem Check.margin (r : Check P I.T s U) (c : Scalars P s γ K L) :
    SpectralSampler.Margin I P γ s :=
  ⟨c.pos,c.bottom_pos,c.coeff,r.spectrum,c.gap,c.precision⟩

theorem trap_entry (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (j : Fin p.n) (x : Vec p) :
    ‖embed P x j - ft (p := p) (idealRoots p d) x j‖^2 ≤
      1.01*(t^2 * (x ⬝ᵥ x)) + 101*(whiteLoss P)^2 := by
  have h : ‖embed P x j - ft (p := p) P.roots x j‖ ≤ whiteLoss P := by
    unfold embed ft
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      round_err (bits P) (P.roots j i * (x i:ℂ))).trans ?_)
    simp [whiteLoss]
  have h' := ft_error ht hs x j
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    (embed P x j) (ft (p := p) P.roots x j) (ft (p := p) (idealRoots p d) x j)) 2
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (10*‖embed P x j-ft (p := p) P.roots x j‖ -
      ‖ft (p := p) P.roots x j-ft (p := p) (idealRoots p d) x j‖/10)]

def Embedded (P : Profile p) (T : Trap p) (d : ℕ) (h : ℝ) := ∀ j x,
  energy (resp (p := p) (viewed P T j) x - resp (p := p) (exactBlock T d j) x) ≤ h^2 * energy x

theorem embed_error {T : Trap p} (r : Check P T s U) (ht : Table P d e)
    (hs : p.n*e^2 ≤ t^2)
    (he : 1.01*(t^2*U^2)+p.tau*(p.mBar*(101*(whiteLoss P)^2)) ≤ h^2) :
    Embedded P T d h := by
  intro j x
  let V := viewed P T j
  let W := exactBlock T d j
  have hc (k) : energy (V k-W k) ≤ 1.01*(t^2*∑ a, trapRow T a k ⬝ᵥ trapRow T a k) +
      p.mBar*(101*(whiteLoss P)^2) := by
    have hx := Finset.sum_le_sum (s := Finset.univ) fun a _ => trap_entry ht hs j (trapRow T a k)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
    exact hx
  have hb : ∑ k, energy (V k-W k) ≤ h^2 := by
    refine (Finset.sum_le_sum fun k _ => hc k).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r.size (sq_nonneg _))
      (by norm_num : (0:ℝ) ≤ 1.01)) le_rfl).trans he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (en_pos _))
  rw [Finset.sum_mul]
  unfold energy
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.sub_apply,resp,← Finset.sum_sub_distrib,← sub_mul,← map_sub]
  have hy := sum_norm_sq (fun i => conj ((V k-W k) i)) x
  rw [en_conj] at hy
  exact hy

theorem resp_norm {T : Trap p} (r : Check P T s U) (j : Fin p.n) (x : CV p.mBar) :
    energy (resp (p := p) (viewed P T j) x) ≤ s^2 * energy x := r.spectrum j x

theorem resp_change {T : Trap p} (r : Check P T s U) (hr : Embedded P T d h)
    (hs : 0 < s) (hh : 0 < h) (j : Fin p.n) (x : CV p.mBar) :
    |energy (resp (p := p) (viewed P T j) x) - energy (resp (p := p) (exactBlock T d j) x)| ≤
      (2*s*h+h^2)*energy x := by
  rw [abs_sub_comm]
  have hl := hr j x
  have hr' : ∀ a b : CV p.tau, energy (a-b) = energy (b-a) := by
    intro a b; simp [energy,norm_sub_rev]
  refine (en_change (a := h/s) (by positivity) (resp_norm r j x) ?_).trans ?_
  · rw [hr',show (h/s)^2*(s^2*energy x) = h^2*energy x by field_simp]; exact hl
  · exact le_of_eq (by field_simp)

theorem exact_bound {T : Trap p} (r : Check P T s U) (hr : Embedded P T d h)
    (hs : 0 < s) (hh : 0 < h) (j : Fin p.n) (x : CV p.mBar) :
    energy (resp (p := p) (exactBlock T d j) x) ≤ (s+h)^2*energy x := by
  linarith [(abs_le.mp (resp_change r hr hs hh j x)).1,resp_norm r j x]

end
end AdvancedEncryption.ExpLUT.Practical.Source
