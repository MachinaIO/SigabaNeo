import PE.ExpLUT
import PE.RingBTVW
import SigabaNeo.Standings

/-!
# Comparing the two implementations

ExpLUT and RingBTVW are `sigaba submission`s to the growing-branching-program problem
(`GrowingBranchingPE`). They fill its predicate slot with their own predicate words, so they are
submissions to two instances of the problem, and Lean does not rank them (docs/DSL.md, §10.4).
This module checks what the harness compares: both are valid at the initial strengths of the
problem's registry, and ExpLUT claims the smaller largest cost (`n^26` against `n^48`).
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

theorem expLUT_valid :
    ExpLUT.LayerFamily.submission.data.Valid (Registry.initial GrowingBranchingPE.assumptions) :=
  ExpLUT.LayerFamily.submission_valid

theorem ringBTVW_valid :
    RingBTVW.LayerProgram.submission.data.Valid
      (Registry.initial GrowingBranchingPE.assumptions) :=
  RingBTVW.LayerProgram.submission_valid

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
      (Finset.mem_univ (PredicateEncryption.Alg.dec : PredicateEncryption.Alg)) :)
  exact lt_of_le_of_lt hE (lt_of_lt_of_le (by decide) hR)

end AdvancedEncryption.PE.BranchingProgram.Growing
