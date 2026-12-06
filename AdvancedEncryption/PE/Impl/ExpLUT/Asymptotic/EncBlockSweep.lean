import PE.Impl.ExpLUT.Asymptotic.EncSymbolicDegree

namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog.EncTight

set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

theorem helper_sweep_degree : pDegree [6,2,1,2,0,3] (work hBlkP σHE) ≤ 12 := by decide +kernel

theorem automorphism_sweep_degree : pDegree [6,2,1,2,0,3] (work autBlkP σAE) ≤ 12 := by decide +kernel

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
