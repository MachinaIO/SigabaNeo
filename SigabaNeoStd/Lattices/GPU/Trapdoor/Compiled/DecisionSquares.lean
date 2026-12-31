import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionThreshold
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Cost

/-!
# The squared image as the first input of the decision

At radix two the proposal image has a single component. Its squared
norm, shifted to the position of the accumulator, is the initial
quadratic term of the circuit, and its upper bits are the leading
Q32.224 word that starts the interval refinement.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform

noncomputable section

variable {w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w} {v : ℤ}

theorem shift_two : Decision.shift 2 = 0 := rfl

theorem squares_nonneg
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) : 0 ≤ v := by
  rw [ht]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

theorem squares_lt (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) : v < 2^112 := by
  have hm : ∀ i, |((flatFin (rowX t))ᵀ *ᵥ p) i| ≤ 2^44 := Lifting.image_bound gen hp
  rw [ht]
  refine ((le_abs_self _).trans (Lifting.sum_range (coordinates_le gen) (B := 2^88)
    (by norm_num) (fun i ↦ ?_) Finset.univ)).trans_lt (by norm_num)
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hm i) 2).trans (by norm_num)

/-- The shifted squared norm is the accumulator before the first refinement. -/
theorem squares_accumulated (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) :
    BitVec.ofInt 352 (v * 2^208) = Gates.accumulated 2 t p 0 := by
  have hs := Decision.shift_le 2
  have hm := Lifting.image_bound gen hp
  apply congrArg (BitVec.ofInt 352)
  rw [Accumulator.exactSum, Finset.sum_range_one, Planes.state_zero, dotProduct,
    ht, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Planes.unpack_initial hs hm i]
    simp only [shift_two]
    ring

/-- The upper bits of the squared norm are the leading fixed-point word. -/
theorem squares_word (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2) :
    v.toNat * 2^144 = Decision.word (Gates.leading 2 t p) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (squares_nonneg ht)
  rw [Gates.leading, Lifting.word_generated gen hp,
    Lifting.total_value (Lifting.column_generated gen) (Lifting.proposal_bound hp), ← ht]
  simp only [shift_two, Nat.sub_zero, Nat.add_zero]
  rw [show (2^208 * (n : ℤ)) = ((2^208 * n : ℕ) : ℤ) by push_cast; rfl,
    Int.toNat_natCast, Int.toNat_natCast]
  omega

/-- Before any refinement both the first term and the partial sum are
the leading word. -/
theorem squares_interval (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : v = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2)
    {R : ℕ} (hr : R = rowBound (flatFin (rowX t))) :
    Decision.endpoints (v.toNat * 2^144) (v.toNat * 2^144) R 0 =
      Decision.interval (flatFin (rowX t)) (Decision.shift 2) p 0 := by
  rw [squares_word gen hp ht, hr]
  change _ = Decision.endpoints (Decision.word (Gates.leading 2 t p))
    (Decision.word (Gates.costAt 2 t p 0)) _ 0
  rw [Gates.cost_zero]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
