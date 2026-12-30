import PE.ExpLUT.Direct.Program
import PE.ExpLUT.NandCosts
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
`GrowingBranchingPE`, as a circuit program (`PE.ExpLUT.Circuit`) with staged NAND circuits
(`PE.ExpLUT.Direct.Program`) and component machine witnesses (`PE.ExpLUT.Impl`).
Correctness uses the four algorithm run laws without a hardness
premise. Weak attribute hiding uses the simulator law and the efficient reduction to circular
Ring-LWE at `Regime.regime Sw`.
-/

namespace AdvancedCryptography
open SigabaNeo SigabaNeo.DSL PE.BranchingProgram.Growing ExpLUT ExpLUT.Arch
open SigabaNeo.Circuit.Direct

private theorem hiding_growth : powTarget 28 = growth(2 ^ (32 * κ)) := by
  apply Size.ext <;> norm_num [powTarget]

sigaba submission ExpLUT : GrowingBranchingPE where
  implementation := explut
  circuits := Compiler.standard
  costs
    setup := NAND.setupCost κ NAND.symbolic "Kpred"
    enc := NAND.encCost κ NAND.symbolic "Kpred"
    keyGen := NAND.keyCost κ NAND.symbolic "Kpred" "layers" "rotations"
    dec := NAND.decCost κ NAND.symbolic "Kpred" "layers" "rotations"
    Sim := NAND.simCost κ NAND.symbolic
  nandParameters := NAND.parameters
  paper := ExpLUT.Arch.Paper.book
  correctness assumes nothing
  attributeHiding assumes CircularRingLWE (regime := Regime.regime Sw)
    with growth(2 ^ (32 * κ))
  proof
    costs
      setup := NAND.setup_exact width_pos
      enc := NAND.enc_exact width_pos
      keyGen := NAND.key_exact width_pos
      dec := NAND.dec_exact width_pos
      Sim := NAND.sim_exact width_pos
    realized := Compiler.standard_correct explut (NAND.supported width) NAND.wired
    circuit := explut_valid
    correctness := Correct.correct _ rfl rfl setupSpec keyGenSpec encSpec decSpec
    attributeHiding := Hide.attributeHidingField _ rfl rfl (by rw [hiding_growth]; rfl)
      setupSpec keyGenSpec encSpec simSpec Red.efficient

end AdvancedCryptography
