import PE.Impl.ExpLUT.Asymptotic.EncRepeatedDegree

namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo.Tape.Prog AdvancedEncryption.ExpLUT.Prog.EncTight
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

theorem helperRestores : restores hBlkP σHE = true := by decide +kernel

theorem autRestores : restores autBlkP σAE = true := by decide +kernel

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
