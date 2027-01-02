import SigabaNeoStd.Lattices.Trapdoor.MP12.Precision
import SigabaNeoStd.Lattices.Trapdoor.MP12.Vector

/-!
# Sampling the perturbation by rejection from a spherical proposal

The acceptance function and the distribution of accepted points use the
same precision correction. No density or summability assumption is needed.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

open Matrix
open scoped Matrix

variable {m k : ℕ} {X : Matrix (Fin m) (Fin k) ℝ} {s g : ℝ}

def perturbMass (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ) :=
  ∑' z : ZV m, rho (cost X s g (realV z))

namespace Gap

theorem mass_pos (_h : Gap X s g) : 0 < perturbMass X s g :=
  lt_of_lt_of_le (rho_pos _) (le_tsum (f := fun z : ZV m ↦ rho (cost X s g (realV z))) 0)

theorem mass_le (h : Gap X s g) : perturbMass X s g ≤ scalarMass s 0 ^ m := by
  rw [← spherical_mass]
  exact tsum_le_tsum fun z ↦ rho_anti (le_add_of_nonneg_right (h.correction_nonneg (realV z)))

theorem mass_lt_top (h : Gap X s g) : perturbMass X s g < ⊤ :=
  lt_of_le_of_lt h.mass_le (ENNReal.pow_lt_top (scalar_finite (by linarith [h.width]) _))

def perturb (h : Gap X s g) : PMF (ZV m) :=
  PMF.normalize (fun z ↦ rho (cost X s g (realV z))) h.mass_pos.ne' h.mass_lt_top.ne

theorem perturb_apply (h : Gap X s g) (p : ZV m) :
    h.perturb p * perturbMass X s g = rho (cost X s g (realV p)) := by
  change rho _ * (perturbMass X s g)⁻¹ * perturbMass X s g = _
  rw [mul_assoc, ENNReal.inv_mul_cancel h.mass_pos.ne' h.mass_lt_top.ne, mul_one]

def white (h : Gap X s g) : PMF (ZV m) :=
  vector (fun _ ↦ scalar (show 7 ≤ s by linarith [h.width]) 0)

theorem white_apply (h : Gap X s g) (p : ZV m) :
    h.white p * scalarMass s 0 ^ m = rho (sq (realV p) / s^2) := by
  exact spherical_apply (by linarith [h.width]) p

def acceptProb (_h : Gap X s g) :=
  perturbMass X s g / (scalarMass s 0)^m

theorem acceptProb_le_one (h : Gap X s g) : h.acceptProb ≤ 1 := by
  rw [acceptProb, ENNReal.div_le_iff (ENNReal.pow_pos (scalar_pos _ _) _).ne'
    (ENNReal.pow_lt_top (scalar_finite (by linarith [h.width]) _)).ne, one_mul]
  exact h.mass_le

/-- Probability of observing a given point and accepting it in a single attempt. -/
theorem accept_point (h : Gap X s g) (p : ZV m) :
    h.white p * rho (correction X s g (realV p)) = h.perturb p * h.acceptProb := by
  have hn := (ENNReal.pow_pos (scalar_pos s 0) m).ne'
  have ht := (ENNReal.pow_lt_top (n := m) (scalar_finite (s := s) (by linarith [h.width]) 0)).ne
  apply (ENNReal.mul_left_inj hn ht).mp
  rw [mul_right_comm, h.white_apply, ← rho_add, mul_assoc (h.perturb p), acceptProb,
    ENNReal.div_mul_cancel hn ht, h.perturb_apply, cost]

end Gap

end
end SigabaNeo.Lattices.Trapdoor.MP12
