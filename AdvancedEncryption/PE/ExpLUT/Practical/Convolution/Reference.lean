import PE.ExpLUT.Practical.Convolution.Projection
import PE.ExpLUT.Practical.Convolution.Spectral

/-! Ideal perturbation obtained by reducing the entire integer Gaussian. Only
the comparison law in Profile changes. The finite sampler is unchanged. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix SigabaNeo.Lattices
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
open BoxGaussian (Digit)
variable {p : Params} [NeZero p.q]

/-- The total fallback on invalid parameters is the same unit-box Gaussian
used in BoxGaussian.reference for an indefinite shape. -/
def reference (t : ℚ) (T : Trap p) : PMF (Column p) := by
  classical
  exact if h : 0 < p.sigma ∧ 0 < t ∧ (cov (operator T) (variance p.sigma) (variance t)).PosDef then
    (perturbLaw h.1 h.2.1 h.2.2).map projectCol
  else BoxGaussian.gaussian 1

theorem reference_eq {t : ℚ} {T : Trap p} (hs : 0 < p.sigma) (ht : 0 < t)
    (h : (cov (operator T) (variance p.sigma) (variance t)).PosDef) :
    reference t T = (perturbLaw hs ht h).map projectCol := by
  unfold reference
  rw [dite_eq_left (And.intro hs (And.intro ht h))]

/-- All integer preimages of the residue column contribute to its mass. -/
theorem reference_apply {t : ℚ} {T : Trap p} (hs : 0 < p.sigma) (ht : 0 < t)
    (h : (BoxGaussian.shape T (variance p.sigma) (variance t)).PosDef)
    (x : Column p) :
    let Q := BoxGaussian.shape T (variance p.sigma) (variance t)
    reference t T x = (∑' y, if x = projectCol y then weight Q y else 0) *
      (∑' y, weight Q y)⁻¹ := by
  classical
  dsimp only
  rw [reference_eq hs ht (by rwa [cov_eq]), PMF.map_apply, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro y
  split <;> simp_all only [perturbLaw, PMF.normalize_apply, cov_eq, zero_mul]

theorem support (t : ℚ) (T : Trap p) (x : Column p) : x ∈ (reference t T).support := by
  unfold reference
  split
  · let y : Coordinate p → ℤ := fun i => (Sum.elim x.1 x.2 i.1 i.2).valMinAbs
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨y, ?_, ?_⟩
    · exact (PMF.mem_support_normalize_iff _ _ _).mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    · simp [y, projectCol, pack]
  · exact (PMF.mem_support_normalize_iff _ _ _).mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

def projected (P : Profile p) : Profile p := { P with reference := reference P.gadgetStd }

theorem sampler_eq (I : Input p) (P : Profile p) :
    untruncated (scheme I (projected P)) = untruncated (scheme I P) := rfl

theorem finite_eq (I : Input p) (P : Profile p) :
    finitePerturb (scheme I (projected P)) = finitePerturb (scheme I P) := rfl

omit [NeZero p.q] in
theorem sigma_pos (P : Profile p) : 0 < p.sigma := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, _⟩ := P.ok
  exact hp

theorem comparison (I : Input p) (P : Profile p)
    (hQ : (BoxGaussian.shape I.T (variance p.sigma) (variance P.gadgetStd)).PosDef)
    (hw : Wide (precZ (operator I.T) (variance p.sigma) (variance P.gadgetStd)))
    (hn : p.tau * p.n ≤ 2^24) (x : Column p) :
    convolution I.T ((projected P).reference I.T) (gadgetBase (scheme I P)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase p x) (densityUpper * targetBase p x) := by
  rw [← cov_eq] at hQ
  have h := pushforward (sigma_pos P) P.gadgetPos hQ hw (by simpa [Digit] using hn)
    (lift_real I.T) projectCol x
  rw [project_mix, project_target, project_gadget I P, ← reference_eq] at h
  exact h

/-- A sufficient bound stated on the exact real lift of [T; I]. -/
def Domain (T : Trap p) (P : Profile p) :=
  Spectral (operator T) (variance p.sigma) (variance P.gadgetStd)

theorem comparison_of_domain (I : Input p) (P : Profile p) (h : Domain I.T P)
    (hu : 64 ≤ Real.pi * variance P.gadgetStd) (hn : p.tau * p.n ≤ 2^24) (x : Column p) :
    convolution I.T ((projected P).reference I.T) (gadgetBase (scheme I P)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase p x) (densityUpper * targetBase p x) := by
  have hb := variance_pos (sigma_pos P)
  exact comparison I P (by rw [← cov_eq]; exact spectral_pos hb h)
    (spectral_wide hb (variance_pos P.gadgetPos) hu h) hn x

end
end AdvancedEncryption.ExpLUT.Practical.Convolution
