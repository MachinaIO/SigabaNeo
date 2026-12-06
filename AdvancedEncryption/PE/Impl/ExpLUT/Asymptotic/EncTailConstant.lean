import PE.Impl.ExpLUT.Asymptotic.EncRepeatedDegree

/-! Register and sweep bounds for the constant part of the encryption tail. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym AdvancedEncryption.ExpLUT.Prog.EncTight

set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

theorem tailConstant_layout : restores c0P σTE = true := by decide +kernel

theorem tailConstant_sweeps : pDegree [6,2,1,2,0,3] (work c0P σTE) ≤ 12 := by decide +kernel

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
