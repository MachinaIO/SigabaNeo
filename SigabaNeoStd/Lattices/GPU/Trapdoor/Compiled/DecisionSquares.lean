import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionThreshold
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Cost

/-!
# The squared image as the first input of the decision

The three planes of a split image and the single plane of an unsplit
image feed the same fixed-point accumulator. The leading word drops the
low 64 bits and the radix-dependent scale.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform

noncomputable section

variable {b w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w} {v : ℤ}

theorem squares_nonneg
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) : 0 ≤ v := by
  rw [ht]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

theorem squares_lt (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) :
    initialWord b v < 2^256 := by
  have h : v ≤ (2:ℤ)^16 * (2^(44+Decision.shift b))^2 := by
    rw [ht]
    refine (le_abs_self _).trans (Lifting.sum_range (coordinates_le gen) (by positivity)
      (fun i ↦ ?_) Finset.univ)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Lifting.image_bound gen hp i) 2
  have hn : v.toNat ≤ 2^16 * (2^(44+Decision.shift b))^2 := by
    exact Int.toNat_le.mpr (by push_cast; exact h)
  have hs := Decision.shift_le b
  refine lt_of_le_of_lt (Nat.mul_le_mul_right (2^(144-2*Decision.shift b)) hn) ?_
  rw [← pow_mul,← pow_add,← pow_add,show 16+(44+Decision.shift b)*2+
    (144-2*Decision.shift b) = 248 by omega]
  decide

/-- The shifted squared norm is the accumulator before the first refinement. -/
theorem squares_accumulated (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) :
    BitVec.ofInt 352 (v * 2^(208-Decision.shift b)) = Gates.accumulated b t p 0 := by
  have hs := Decision.shift_le b
  have hm := Lifting.image_bound gen hp
  apply congrArg (BitVec.ofInt 352)
  rw [Accumulator.exactSum, Finset.sum_range_one, Planes.state_zero, dotProduct,
    ht, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Planes.unpack_initial hs hm i]
    ring

/-- The upper bits of the squared norm are the leading fixed-point word. -/
theorem squares_word (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) :
    initialWord b v = Decision.word (Gates.leading b t p) := by
  rw [Gates.leading, Lifting.word_generated gen hp,
    Lifting.total_value (Lifting.column_generated gen) (Lifting.proposal_bound hp), ← ht,
    mul_comm,Int.toNat_mul (squares_nonneg ht) (by positivity)]
  have p : ((2:ℤ)^(208-Decision.shift b)).toNat = 2^(208-Decision.shift b) := by
    norm_cast
  rw [p,← scaled,scaled_eq,Nat.mul_div_cancel _ (by positivity)]

/-- Before any refinement both the first term and the partial sum are
the leading word. -/
theorem squares_interval (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2)
    {R : ℕ} (hr : R = rowBound (flatFin (rowX t))) :
    Decision.endpoints (initialWord b v) (initialWord b v) R 0 =
      Decision.interval (flatFin (rowX t)) (Decision.shift b) p 0 := by
  rw [squares_word gen hp ht, hr]
  change _ = Decision.endpoints (Decision.word (Gates.leading b t p))
    (Decision.word (Gates.costAt b t p 0)) _ 0
  rw [Gates.cost_zero]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
