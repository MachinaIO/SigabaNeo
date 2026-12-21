import PE.ExpLUT.Practical.Convolution.Laws
import PE.ExpLUT.Practical.CosetTransfer

/-! Factor the integer convolution, then remove all normalizing constants by
summing a cross-product inequality. Pushforward preserves both inequalities. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix SigabaNeo.Lattices
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open ConcreteTV

def mix (L : (κ → ℤ) → ι → ℤ) (p : PMF (ι → ℤ)) (q : PMF (κ → ℤ)) :=
  p.bind fun y => q.map fun z => y + L z

omit [Fintype ι] [Fintype κ] in
theorem mix_apply (L : (κ → ℤ) → ι → ℤ) (p : PMF (ι → ℤ)) (q : PMF (κ → ℤ)) (x : ι → ℤ) :
    mix L p q x = ∑' z, p (x - L z) * q z := by
  classical
  simp only [mix, PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single (x - L z), sub_add_cancel, ite_eq_left rfl]
  intro y hy
  rw [ite_eq_right, mul_zero]
  exact fun he => hy ((eq_sub_iff_add_eq).mpr he.symm)

variable {α β : Type}

/-- Summation eliminates the shared scale, without dividing in ENNReal. -/
theorem normalize_ratio {p q : PMF α} {K : ℝ≥0∞}
    (h : ∀ x y, p x * q y ≤ K * (p y * q x)) (x : α) : p x ≤ K * q x := by
  have he := tsum_le_tsum (h x)
  rwa [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at he

theorem map_ratio {p q : PMF α} {K : ℝ≥0∞}
    (h : ∀ x, p x ≤ K * q x) (f : α → β) (y : β) : p.map f y ≤ K * q.map f y := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  split
  · exact h x
  · simp

def K := ENNReal.ofReal (1+1/2^133)

theorem transfer {p q : PMF α} (h : ∀ x y, p x * q y ≤ K * (p y * q x))
    (f : α → β) (y : β) : p.map f y ∈
    Set.Icc (ENNReal.ofReal (1-ε) * q.map f y) (densityUpper * q.map f y) := by
  have rev (x z : α) : q x * p z ≤ K * (q z * p x) := by
    rw [mul_comm (q x), mul_comm (q z)]
    exact h z x
  constructor
  · refine (mul_le_mul_right (map_ratio (normalize_ratio rev) f y) _).trans ?_
    rw [← mul_assoc]
    have le : ENNReal.ofReal (1-ε) * K ≤ 1 := by
      rw [K, ← ENNReal.ofReal_mul (by norm_num [ε]), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num [ε])
    exact (mul_le_mul_left le _).trans_eq (one_mul _)
  · exact (map_ratio (normalize_ratio h) f y).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num [ε])) _)

variable [DecidableEq ι] [DecidableEq κ] {s t : ℚ} {A : Matrix ι κ ℝ}
    {L : (κ → ℤ) → ι → ℤ}

theorem factor (hs : 0 < s) (ht : 0 < t)
    (hQ : (cov A (variance s) (variance t)).PosDef)
    (hl : ∀ z, realVec (L z) = A *ᵥ realVec z) (x : ι → ℤ) :
    mix L (perturbLaw hs ht hQ) (sphereLaw κ ht) x =
    spherical s x * ((∑' y, weight (cov A (variance s) (variance t)) y)⁻¹ * normFactor κ t) *
      theta (precZ A (variance s) (variance t)) (shiftZ A (variance s) (variance t) (realVec x)) := by
  rw [mix_apply, theta, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  have hv : realVec (x - L z) = realVec x - A *ᵥ realVec z := by
    rw [← hl]; ext; simp [realVec]
  rw [perturbLaw, PMF.normalize_apply, sphereLaw_apply, mul_mul_mul_comm,
    weight, hv, spherical, ← kernel_add, square (variance_pos hs) (variance_pos ht) hQ,
    kernel_add, spherical]
  ac_rfl

theorem pushforward (hs : 0 < s) (ht : 0 < t)
    (hQ : (cov A (variance s) (variance t)).PosDef)
    (hw : Wide (precZ A (variance s) (variance t))) (hn : Fintype.card κ ≤ 2^24)
    (hl : ∀ z, realVec (L z) = A *ᵥ realVec z) (f : (ι → ℤ) → β) (y : β) :
    (mix L (perturbLaw hs ht hQ) (sphereLaw κ ht)).map f y ∈
      Set.Icc (ENNReal.ofReal (1-ε) * (sphereLaw ι hs).map f y)
        (densityUpper * (sphereLaw ι hs).map f y) := by
  apply transfer
  intro x w
  rw [factor hs ht hQ hl, factor hs ht hQ hl, sphereLaw_apply, sphereLaw_apply]
  refine (mul_le_mul_left (mul_le_mul_right (shifted_ratio hw hn
    (shiftZ A (variance s) (variance t) (realVec x))
    (shiftZ A (variance s) (variance t) (realVec w))) _) _).trans_eq ?_
  unfold K
  ac_rfl

end
end AdvancedEncryption.ExpLUT.Practical.Convolution
