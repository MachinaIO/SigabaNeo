import PE.ExpLUT.Correct
import PE.ExpLUT.Efficient
import PE.ExpLUT.RunSetupLaw
import PE.ExpLUT.RunEncSpec
import PE.ExpLUT.RunKeyGen
import PE.ExpLUT.RunDecFinal
import PE.ExpLUT.RunSim

/-! # The ExpLUT submission

Predicate encryption from lookup tables over exponents (ePrint 2026/2539 §5.1) for the problem
`GrowingBranchingPE`, answered by the graph `explut` (`PE.ExpLUT.Graph`), whose IRs are all
implemented by Turing machines (`PE.ExpLUT.Impl`). Correctness assumes nothing; attribute hiding
assumes circular Ring-LWE at the schedule `Schedule.schedule Sw`, hard at `2^{32 κ}`.

* correctness: `Correct.correct` from the run laws `setupSpec`, `keyGenSpec`, `encSpec`, `decSpec`;
* attribute hiding: `Hide.attributeHidingField` from the run laws, the simulator law `simSpec` and
  the efficient reduction graph `Red.efficient`.
-/

namespace AdvancedEncryption.ExpLUT
open SigabaNeo SigabaNeo.DSL AdvancedEncryption.PE.BranchingProgram.Growing Arch

private theorem hiding_growth : powTarget 28 = growth(2 ^ (32 * κ)) := by
  apply Growth.ext <;> norm_num [powTarget]

sigaba submission Submission : GrowingBranchingPE where
  implementation := explut
  correctness assumes nothing
  attributeHiding assumes circularRingLWE (shape := Schedule.schedule Sw) at size κ
    with growth(2 ^ (32 * κ))
  proof
    graph := explut_valid
    correctness := Correct.correct _ rfl rfl setupSpec keyGenSpec encSpec decSpec
    attributeHiding := Hide.attributeHidingField _ rfl rfl (by rw [hiding_growth]; rfl)
      setupSpec keyGenSpec encSpec simSpec Red.efficient

end AdvancedEncryption.ExpLUT
