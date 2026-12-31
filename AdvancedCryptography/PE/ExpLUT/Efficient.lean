import PE.ExpLUT.MP12.Hiding
import PE.ExpLUT.ReductionKey
import PE.ExpLUT.ReductionOracle
import PE.ExpLUT.ReductionNx
import PE.ExpLUT.ReductionAssemble
import PE.ExpLUT.ReductionCost

/-! Efficiency of the reduction that retains the selected programming coins. -/

namespace AdvancedCryptography.ExpLUT.Red
open AdvancedCryptography.PE.BranchingProgram

/-- **The reduction is efficient**: every adversary within the budget `2^κ` has a reduction circuit
realizing the simulated experiment at cost at most `F κ ≤ 2^{28 κ}` times its own. -/
theorem efficient : MP12.EfficientK (keyR Arch.Sw Growing.width_pos) :=
  heffC_of keyLaw (Oracle.oracleGoal _ _ _) setupGoal (assembleGoal _ _ _) costGoal

end AdvancedCryptography.ExpLUT.Red
