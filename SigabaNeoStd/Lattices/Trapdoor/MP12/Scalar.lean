import SigabaNeoStd.Lattices.Trapdoor.MP12.Quadratic

/-!
# Scalar Gaussian draws and products

A fixed factor bounds the unnormalized weight at *every* outcome and
target. In particular, zero mass remains zero through composition.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

variable {s : ℝ} {n k : ℕ}

theorem rho_sum {ι : Type} (f : ι → ℝ) (t : Finset ι) :
    rho (∑ i ∈ t, f i) = ∏ i ∈ t, rho (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, rho_add, ih, Finset.prod_insert ha]

theorem Band.prod {ι : Type} {a b : ι → ℝ≥0∞} (t : Finset ι) (h : ∀ i, Band ℓ k (a i) (b i)) :
    Band ℓ (t.card * k) (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Band]
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm, Finset.prod_insert hi,
      Finset.prod_insert hi]
    exact (h i).mul ih

theorem Band.zero (k : ℕ) : Band ℓ k 0 0 := by simp [Band]

theorem Band.eq_zero {c : ℝ≥0∞} (h : Band ℓ k c 0) : c = 0 :=
  (mul_eq_zero.mp (nonpos_iff_eq_zero.mp h.1)).resolve_right (ENNReal.pow_pos (lower_pos ℓ) _).ne'

theorem scalar_pos (s c : ℝ) : 0 < scalarMass s c :=
  lt_of_lt_of_le (rho_pos _) (le_tsum (f := fun j : ℤ ↦ rho (((j : ℝ)-c)^2/s^2)) 0)

theorem scalar_finite (hs : 7 ≤ s) (c : ℝ) : scalarMass s c < ⊤ :=
  lt_of_le_of_lt (scalar_band (ℓ := 0) (by simpa [floorWidth, amp] using hs) c).2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top (upper_lt_top _)))

def scalar (hs : 7 ≤ s) (c : ℝ) : PMF ℤ :=
  PMF.normalize (fun j : ℤ ↦ rho (((j : ℝ)-c)^2 / s^2)) (scalar_pos s c).ne'
    (scalar_finite hs c).ne

theorem scalar_weight (hs : 7 ≤ s) (c : ℝ) (j : ℤ) :
    scalar hs c j * scalarMass s c = rho (((j : ℝ)-c)^2 / s^2) := by
  change rho _ * (scalarMass s c)⁻¹ * scalarMass s c = _
  rw [mul_assoc, ENNReal.inv_mul_cancel (scalar_pos s c).ne' (scalar_finite hs c).ne, mul_one]

theorem scalar_law (hs : floorWidth ℓ ≤ s) (c : ℝ) (j : ℤ) :
    Band ℓ 1 (scalar ((floorWidth_ge _).trans hs) c j * ENNReal.ofReal s) (rho (((j : ℝ)-c)^2 / s^2)) := by
  rw [← scalar_weight ((floorWidth_ge _).trans hs)]
  exact (scalar_band hs c).scale _

theorem spherical_mass (s : ℝ) (n : ℕ) :
    ∑' z : ZV n, rho (sq (realV z) / s^2) = scalarMass s 0 ^ n := by
  unfold scalarMass
  rw [← tsum_pi_prod]
  refine tsum_congr fun z ↦ ?_
  simp only [sq, realV, sub_zero, Finset.sum_div, rho_sum]

/-- A single mass scale works for every target. The factor measures the
variation of the conditional normalizers across all calls to the sampler. -/
def Balanced {α β : Type} [DecidableEq β] (ℓ k : ℕ) (law : β → PMF α)
    (synd : α → β) (weight : α → ℝ≥0∞) : Prop :=
  ∃ d : ℝ≥0∞, 0 < d ∧ d < ⊤ ∧ ∀ v z,
    Band ℓ k (law v z * d) (if synd z = v then weight z else 0)

end
end SigabaNeo.Lattices.Trapdoor.MP12
