import PE.ExpLUT.Practical.Convolution.Normalizer
import PE.ExpLUT.Practical.Convolution.Reference
import PE.ExpLUT.Practical.GadgetChecks

/-! Projected integer convolution for each concrete profile. The only remaining
input condition for the convolution is the spectral bound on the real lift. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix Cslib.Probability PreimageSampling SpectralSampler ConcreteTV FinitePE
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {p : Params} [NeZero p.q]

/-- Use the existing fixed-input override in ConcreteTV.column_comparison. -/
theorem analytic (I : Input p) (P : Profile p) (h : Domain I.T P)
    (hu : 64 ≤ Real.pi * variance P.gadgetStd)
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n * p.tau ≤ 2^20)
    (hs : CloseTo (untruncated (scheme I P)) (reference P.gadgetStd I.T) (ENNReal.ofReal ε)) :
    Analytic I { P with reference := fun _ => reference P.gadgetStd I.T } := by
  have hd := Gadget.density I { P with reference := fun _ => reference P.gadgetStd I.T } hw hn
  have hn' : p.tau * p.n ≤ 2^24 := by rw [Nat.mul_comm]; omega
  exact analytic_of_density I _ hd (fun x _ => comparison_of_domain I P h hu hn' x) hs hf hw hn

omit [NeZero p.q] in
/-- The domain includes the zero trapdoor for the concrete parameter choices. -/
theorem zero_domain (P : Profile p) (hb : 2 * variance P.gadgetStd ≤ variance p.sigma) :
    Domain (0 : Trap p) P := by
  intro y
  have e : (operator (0 : Trap p))ᵀ *ᵥ y =
      fun i : BoxGaussian.Digit p => y (.inr i.1, i.2) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
      operator, BoxGaussian.entry, Cslib.rotMatrix, ite_mul, Prod.ext_iff, ite_and]
  rw [e]
  have hl : (fun i : BoxGaussian.Digit p => y (.inr i.1, i.2)) ⬝ᵥ
      (fun i : BoxGaussian.Digit p => y (.inr i.1, i.2)) ≤ y ⬝ᵥ y := by
    simp only [dotProduct, BoxGaussian.Digit, Coordinate, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  exact (mul_le_mul_of_nonneg_left hl (by unfold variance; positivity)).trans
    (mul_le_mul_of_nonneg_right hb (dot_nonneg y))

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_width : 64 ≤ Real.pi * variance smallProfile.gadgetStd := by
  have ht : (8:ℚ) ≤ smallProfile.gadgetStd := by decide +kernel
  have hr : (8:ℝ) ≤ smallProfile.gadgetStd := by exact_mod_cast ht
  unfold variance
  nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (sq_nonneg (smallProfile.gadgetStd : ℝ))]

theorem small_zero : Domain (0 : Trap small) smallProfile := by
  apply zero_domain
  unfold variance
  exact_mod_cast (show 2 * smallProfile.gadgetStd ^ 2 ≤ small.sigma ^ 2 by decide +kernel)

theorem small_convolution (I : Input small) (h : Domain I.T smallProfile) (x : Column small) :
    convolution I.T (reference smallProfile.gadgetStd I.T) (gadgetBase (scheme I smallProfile)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase small x) (densityUpper * targetBase small x) :=
  comparison_of_domain I _ h small_width (by decide +kernel) x

theorem small_analytic (I : Input small) (h : Domain I.T smallProfile)
    (hs : CloseTo (untruncated (scheme I smallProfile))
      (reference smallProfile.gadgetStd I.T) (ENNReal.ofReal ε)) :
    Analytic I { smallProfile with reference := fun _ => reference smallProfile.gadgetStd I.T } :=
  analytic I _ h small_width rfl small_gpv_width (by decide +kernel) hs

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_width : 64 ≤ Real.pi * variance noisyProfile.gadgetStd := by
  have ht : (8:ℚ) ≤ noisyProfile.gadgetStd := by decide +kernel
  have hr : (8:ℝ) ≤ noisyProfile.gadgetStd := by exact_mod_cast ht
  unfold variance
  nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (sq_nonneg (noisyProfile.gadgetStd : ℝ))]

theorem noisy_zero : Domain (0 : Trap smallNoisy) noisyProfile := by
  apply zero_domain
  unfold variance
  exact_mod_cast (show 2 * noisyProfile.gadgetStd ^ 2 ≤ smallNoisy.sigma ^ 2 by decide +kernel)

theorem noisy_convolution (I : Input smallNoisy) (h : Domain I.T noisyProfile) (x : Column smallNoisy) :
    convolution I.T (reference noisyProfile.gadgetStd I.T) (gadgetBase (scheme I noisyProfile)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase smallNoisy x) (densityUpper * targetBase smallNoisy x) :=
  comparison_of_domain I _ h noisy_width (by decide +kernel) x

theorem noisy_analytic (I : Input smallNoisy) (h : Domain I.T noisyProfile)
    (hs : CloseTo (untruncated (scheme I noisyProfile))
      (reference noisyProfile.gadgetStd I.T) (ENNReal.ofReal ε)) :
    Analytic I { noisyProfile with reference := fun _ => reference noisyProfile.gadgetStd I.T } :=
  analytic I _ h noisy_width rfl noisy_gpv_width (by decide +kernel) hs

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_width : 64 ≤ Real.pi * variance calendarProfile.gadgetStd := by
  have ht : (8:ℚ) ≤ calendarProfile.gadgetStd := by decide +kernel
  have hr : (8:ℝ) ≤ calendarProfile.gadgetStd := by exact_mod_cast ht
  unfold variance
  nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (sq_nonneg (calendarProfile.gadgetStd : ℝ))]

theorem calendar_zero : Domain (0 : Trap calendar) calendarProfile := by
  apply zero_domain
  unfold variance
  exact_mod_cast (show 2 * calendarProfile.gadgetStd ^ 2 ≤ calendar.sigma ^ 2 by decide +kernel)

theorem calendar_convolution (I : Input calendar) (h : Domain I.T calendarProfile) (x : Column calendar) :
    convolution I.T (reference calendarProfile.gadgetStd I.T) (gadgetBase (scheme I calendarProfile)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase calendar x) (densityUpper * targetBase calendar x) :=
  comparison_of_domain I _ h calendar_width (by decide +kernel) x

theorem calendar_analytic (I : Input calendar) (h : Domain I.T calendarProfile)
    (hs : CloseTo (untruncated (scheme I calendarProfile))
      (reference calendarProfile.gadgetStd I.T) (ENNReal.ofReal ε)) :
    Analytic I { calendarProfile with reference := fun _ => reference calendarProfile.gadgetStd I.T } :=
  analytic I _ h calendar_width rfl calendar_gpv_width (by decide +kernel) hs

end
end AdvancedEncryption.ExpLUT.Practical.Convolution
