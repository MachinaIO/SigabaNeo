import PE.Impl.ExpLUT.Asymptotic.EncRepeatedDegree

/-! The outer attribute loop uses its 16-bit unary counter. Its body is checked once
on an invariant layout, independently of fixed-point inference for the whole loop. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog.EncTight

def attributeRegisters := aSet σTE 39 (pC 16)
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

theorem attributeBodyRestores : restores cinBody attributeRegisters = true := by decide +kernel
theorem attributeBodySweeps : pDegree [6,2,1,2,0,3] (work cinBody attributeRegisters) ≤ 12 := by decide +kernel

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
