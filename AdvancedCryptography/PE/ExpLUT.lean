import SigabaNeoDSL.Synthesis
import PE.ExpLUT.Correct
import PE.ExpLUT.Paper
import PE.ExpLUT.Efficient
import PE.ExpLUT.RunSetupLaw
import PE.ExpLUT.RunEncSpec
import PE.ExpLUT.RunKeyGen
import PE.ExpLUT.RunDecFinal
import PE.ExpLUT.RunSim
import PE.ExpLUT.SimTrapRev
import PE.ExpLUT.RunDecBad
import PE.ExpLUT.RunKeyBad

/-! # ExpLUT

Predicate encryption from lookup tables over exponents (ePrint 2026/2539 §5.1) for
`GrowingBranchingPE`, as a circuit program (`PE.ExpLUT.Circuit`) whose Components are implemented by Turing
machines (`PE.ExpLUT.Impl`). Correctness uses the four algorithm run laws without a hardness
premise. Weak attribute hiding uses the simulator law and the efficient reduction to circular
Ring-LWE at `Regime.regime Sw`.
-/

namespace AdvancedCryptography
open SigabaNeo SigabaNeo.DSL PE.BranchingProgram.Growing ExpLUT ExpLUT.Arch

private theorem hiding_growth : powTarget 28 = growth(2 ^ (32 * κ)) := by
  apply Growth.ext <;> norm_num [powTarget]

sigaba submission ExpLUT : GrowingBranchingPE where
  implementation := explut
  controllers := SigabaNeo.Circuit.Controller.proofWitness GrowingBranchingPE explut
  paper := ExpLUT.Arch.Paper.book
  correctness assumes nothing
  attributeHiding assumes CircularRingLWE (regime := Regime.regime Sw)
    with growth(2 ^ (32 * κ))
  proof
    realized := fun _ _ => SigabaNeo.Circuit.Controller.compile_correct _
    circuit := explut_valid
    correctness := Correct.correct _ rfl rfl setupSpec keyGenSpec encSpec decSpec
    attributeHiding := Hide.attributeHidingField _ rfl rfl (by rw [hiding_growth]; rfl)
      setupSpec keyGenSpec encSpec simSpec Red.efficient

end AdvancedCryptography
