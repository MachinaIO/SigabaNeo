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

variable (S : ℕ) (hS : 0 < S)

theorem expLUT_valid :
    (ExpLUT.LayerFamily.submission S hS).Valid (Registry.initial (GrowingBranchingPE.assumptions S hS)) :=
  ExpLUT.LayerFamily.submission_valid S hS

theorem ringBTVW_valid :
    (RingBTVW.LayerProgram.submission S hS).Valid
      (Registry.initial (GrowingBranchingPE.assumptions S hS)) :=
  RingBTVW.LayerProgram.submission_valid S hS

/-- ExpLUT's largest claimed cost is below RingBTVW's. -/
theorem expLUT_maxCost_lt :
    (ExpLUT.LayerFamily.submission S hS).maxCost <
      (RingBTVW.LayerProgram.submission S hS).maxCost := by
  have hE : (ExpLUT.LayerFamily.submission S hS).maxCost ≤
      ((Growth.polynomial 26 (by decide) : Growth) : CostRate) :=
    Finset.sup_le fun a _ => by
      cases a
      · show ((Growth.polynomial 25 (by decide) : Growth) : CostRate) ≤ _; decide
      all_goals show ((Growth.polynomial 26 (by decide) : Growth) : CostRate) ≤ _; decide
  have hR : ((Growth.polynomial 48 (by decide) : Growth) : CostRate) ≤
      (RingBTVW.LayerProgram.submission S hS).maxCost :=
    (Finset.le_sup (f := (RingBTVW.LayerProgram.submission S hS).cost)
      (Finset.mem_univ (PredicateEncryption.Alg.dec : (RingBTVW.LayerProgram.problem S hS).Alg)) :)
  exact lt_of_le_of_lt hE (lt_of_lt_of_le (by decide) hR)

end AdvancedEncryption.PE.BranchingProgram.Growing
