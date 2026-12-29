import PE.ExpLUT.ReductionCostCircuit
import PE.ExpLUT.ReductionGoals

/-!
# Uniform cost of the attribute-hiding reduction

The description and exact work of the transformed circuit have a common polynomial
majorant. Its degree in the adversary's cost is at most twelve for every index, including
calls for which the source algorithm is missing or rejects its input.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo Cost

private theorem empty_le_overhead (M D : ℕ) : emptyProgram.cost ≤ overhead M D := by
  change 1 ≤ _
  unfold overhead
  repeat apply Nat.le_add_right_of_le
  exact le_rfl

private theorem query_limit (C : Consts) : C.L + 1 ≤ limit C := by
  refine le_trans ?_ (aux_bounds C).1
  unfold initial
  omega

/-- A uniform bound for the actual reduction program at every index. -/
theorem reduction_cost (S : ℕ) :
    ∃ c d : ℕ, ∀ (κ : ℕ) (A : Program 3),
      (reduction S κ A).cost ≤ c * (κ + 1) ^ d * (A.cost + 1) ^ 12 := by
  obtain ⟨F, hF, hR⟩ := resources
  obtain ⟨hx, hy⟩ := limits_poly S
  obtain ⟨c, d, hc⟩ := overhead_poly hy (hF.compose hx hy)
  refine ⟨c, d, fun κ A ↦ ?_⟩
  refine le_trans ?_ (hc (κ, A.cost) trivial)
  let C := consts S κ A
  change (reduction S κ A).cost ≤ overhead (limit C) (F (base C, limit C))
  unfold reduction
  split
  · next a ha =>
      split
      · exact circuit_bound (hR C A.circuit A.κ a) (query_limit C) ha
      · exact empty_le_overhead _ _
  · exact empty_le_overhead _ _

/-- The bound meets the degree budget used by the security proof. -/
theorem costGoal {S : ℕ} : CostGoal S := by
  obtain ⟨c, d, h⟩ := reduction_cost S
  exact ⟨c, d, 12, by decide, h⟩

end AdvancedCryptography.ExpLUT.Red
