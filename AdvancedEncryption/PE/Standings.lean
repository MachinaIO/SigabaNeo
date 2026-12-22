import PE.ExpLUT
import PE.RingBTVW
import SigabaNeo.Standings

/-!
# Comparing the two implementations

Both submissions use the same predicate class and registry. The largest claimed
algorithm cost has degree 26 for ExpLUT and 48 for RingBTVW.
-/

namespace AdvancedEncryption.PE.BranchingProgram.Growing

open SigabaNeo

/- The problem must accept any submitted schedule. Check both the actual game at
each size and the initial strength, independently of the two entries below. -/
section
open SigabaNeo.Lattices

example (θ : Schedule CircularRingLWE.Params) (n : ℕ) :
    (GrowingBranchingPE.assumptions 0).problem θ n = (CircularRingLWE.Game (θ.params n)).problem ∧
    (GrowingBranchingPE.assumptions 0).H θ = θ.strength :=
  ⟨rfl, rfl⟩

example (θ : Schedule RingLWE.Params) (n : ℕ) :
    (GrowingBranchingPE.assumptions 1).problem θ n = (RingLWE.Game (θ.params n)).problem ∧
    (GrowingBranchingPE.assumptions 1).H θ = θ.strength :=
  ⟨rfl, rfl⟩

end

/-- ExpLUT's largest claimed cost is below RingBTVW's. -/
theorem expLUT_maxCost_lt :
    ExpLUT.LayerFamily.submission.data.maxCost <
      RingBTVW.LayerProgram.submission.data.maxCost := by
  have hE : ExpLUT.LayerFamily.submission.data.maxCost ≤
      ((Growth.polynomial 26 (by decide) : Growth) : CostRate) :=
    Finset.sup_le fun a _ => by
      cases a
      · show ((Growth.polynomial 25 (by decide) : Growth) : CostRate) ≤ _; decide
      all_goals show ((Growth.polynomial 26 (by decide) : Growth) : CostRate) ≤ _; decide
  have hR : ((Growth.polynomial 48 (by decide) : Growth) : CostRate) ≤
      RingBTVW.LayerProgram.submission.data.maxCost :=
    (Finset.le_sup (f := RingBTVW.LayerProgram.submission.data.cost)
      (Finset.mem_univ (PredicateEncryption.Alg.dec : GrowingBranchingPE.Alg)) :)
  exact lt_of_le_of_lt hE (lt_of_lt_of_le (by decide) hR)

end AdvancedEncryption.PE.BranchingProgram.Growing
