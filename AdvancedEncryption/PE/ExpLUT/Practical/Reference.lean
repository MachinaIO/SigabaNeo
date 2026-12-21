import PE.ExpLUT.Practical.PracticalProfiles

/-! The functional placeholder perturbation cannot witness the pointwise
convolution lower bound. This concerns the comparison law only. -/

namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV
open PreimageSampling SpectralSampler FinitePE
open scoped ENNReal
noncomputable section

variable {p : Params} [NeZero p.q]

/-- Every fiber contains a point outside the image of the trapdoor stack.
Its left component can be shifted independently before correcting the syndrome. -/
theorem zero_reference_impossible (I : Input p) (P : Profile p)
    (hz : P.reference I.T = PMF.pure 0) : ¬Analytic I P := by
  classical
  intro h
  obtain ⟨_, _, _, hc⟩ := h.masses
  obtain ⟨⟨k,hk⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hb, _, _, _, _, _, _,
    hp, hq, _⟩ := P.ok
  let i : Fin p.mBar := ⟨0, hm.trans_le hb⟩
  let j : Fin p.n := ⟨0, by rw [hk]; positivity⟩
  let y : Column p := (fun _ _ => 1, 0)
  let d := representative (I.u - row I y)
  let x := y + stack I.T d
  have hx : x ∈ fiber I := by
    change row I (y + stack I.T d) = I.u
    rw [row_add, row_stack]
    have hr : G d = I.u - row I y := Compact.reconstruct_flat P.ok _
    rw [hr, add_sub_cancel]
  have hout (z : Digits p) : x - stack I.T z ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    have hd : d = z := by simpa [x, y, stack] using congrArg Prod.snd heq
    subst z
    have hy : y = 0 := add_right_cancel (show y + stack I.T d = 0 + stack I.T d by
      rw [zero_add]; exact heq)
    have ho : (1 : ZMod p.q) = 0 := congrFun (congrFun (congrArg Prod.fst hy) i) j
    have hv := congrArg ZMod.val ho
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    contradiction
  have hz' : convolution I.T (P.reference I.T) (gadgetBase (scheme I P)) x = 0 := by
    rw [convolution_apply, hz]
    rw [← tsum_zero (β := Digits p) (α := ℝ≥0∞)]
    apply tsum_congr
    intro z
    simp [PMF.pure_apply, hout z]
  have he := hc x hx
  rw [hz'] at he
  have ht := target_support P.ok x
  rw [PMF.mem_support_iff] at ht
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num [ε])).ne'
    ht) (nonpos_iff_eq_zero.mp he)

local instance : NeZero small.q := ⟨by decide +kernel⟩
local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩
local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem small_reference (I : Input small) (x : Column small) :
    x ∈ (smallProfile.reference I.T).support :=
  BoxGaussian.support _ _ _

theorem noisy_reference (I : Input smallNoisy) (x : Column smallNoisy) :
    x ∈ (noisyProfile.reference I.T).support :=
  BoxGaussian.support _ _ _

theorem calendar_reference (I : Input calendar) (x : Column calendar) :
    x ∈ (calendarProfile.reference I.T).support :=
  BoxGaussian.support _ _ _

/-- Includes both the post-rounding variance and the smaller pre-rounding
variance. Increasing the coefficient to the Schur value cannot fix this. -/
def Overloaded (P : Profile p) : Prop :=
  ∀ b g : ℝ, b ≤ (p.sigma : ℝ)^2 → (P.gadgetStd : ℝ)^2 ≤ g →
    ¬(BoxGaussian.shape (BoxGaussian.constantTrap p) b g).PosSemidef

theorem small_overloaded : Overloaded smallProfile := by
  apply BoxGaussian.obstruction smallProfile.gadgetStd (by decide +kernel) (by decide) (by decide)
  change (small.sigma : ℝ)^2 <
    ((((small.betaG : ℚ) + 1) * trapdoorStdDev : ℚ) : ℝ)^2 * _
  norm_num [small, trapdoorStdDev]

theorem noisy_overloaded : Overloaded noisyProfile := by
  apply BoxGaussian.obstruction noisyProfile.gadgetStd (by decide +kernel) (by decide) (by decide)
  change (smallNoisy.sigma : ℝ)^2 <
    ((((smallNoisy.betaG : ℚ) + 1) * trapdoorStdDev : ℚ) : ℝ)^2 * _
  norm_num [smallNoisy, small, trapdoorStdDev]

theorem calendar_overloaded : Overloaded calendarProfile := by
  apply BoxGaussian.obstruction calendarProfile.gadgetStd (by decide +kernel) (by decide) (by decide)
  change (calendar.sigma : ℝ)^2 <
    ((((calendar.betaG : ℚ) + 1) * trapdoorStdDev : ℚ) : ℝ)^2 * _
  norm_num [calendar, trapdoorStdDev]

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV
