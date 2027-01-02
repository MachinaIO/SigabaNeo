import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Prog

/-!
# Syntactic properties of the coefficient program

`innerG` never lengthens a word, is well formed and data oblivious, and leaves the counter of the
coefficients, the template of the coins and the empty output register alone.
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

theorem noGrow_innerG : innerG.NoGrow := by decide

theorem wf_innerG : innerG.WF := wf_of_wfB (by decide)

theorem pres5_innerG : innerG.Preserves 5 := preserves_of_preservesB (by decide)

theorem pres10_innerG : innerG.Preserves 10 := preserves_of_preservesB (by decide)

theorem pres16_innerG : innerG.Preserves 16 := preserves_of_preservesB (by decide)

theorem obl_innerG : innerG.Obl := by
  unfold innerG attemptBody readA testsA selectA negA commitA testBody tripleBody cmpW
    hornerStepG condSub shiftL push sin setZero andF andNotF orF xorF selF
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | (refine Obl.ifBit _ ?_ ?_ rfl)

end SigabaNeo.ComponentMachines.Gaussian
