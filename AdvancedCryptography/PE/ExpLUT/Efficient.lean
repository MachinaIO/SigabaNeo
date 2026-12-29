import PE.ExpLUT.Hiding
import PE.ExpLUT.ReductionKey
import PE.ExpLUT.ReductionOracle
import PE.ExpLUT.ReductionNx
import PE.ExpLUT.ReductionAssemble
import PE.ExpLUT.ReductionCost

/-! # Efficiency of the attribute-hiding reduction

`Hide.Efficient`, the premise of `Hide.attributeHidingField`, from the goals of the reduction
circuit (`PE.ExpLUT.ReductionGoals`): the key law at the ideal key law `Hide.keyWI`, the oracle
simulation, the setup, the assembly and the cost bound. -/

namespace AdvancedCryptography.ExpLUT.Red
open AdvancedCryptography.PE.BranchingProgram

/-- **The reduction is efficient**: every adversary within the budget `2^κ` has a reduction circuit
realizing the simulated experiment at cost at most `F κ ≤ 2^{28 κ}` times its own. -/
theorem efficient : Hide.Efficient :=
  heffC_of keyLaw (Oracle.oracleGoal _ _ _) setupGoal (assembleGoal _ _ _) costGoal

end AdvancedCryptography.ExpLUT.Red
