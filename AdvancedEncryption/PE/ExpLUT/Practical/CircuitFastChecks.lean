import PE.ExpLUT.Practical.CircuitFast.Listing
import PE.ExpLUT.Practical.CircuitFast.CenterGates

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
/-! Finite gates for RadixTwo.core, with a separate optional calendar
guard. The executable center emitter has its own wire format. -/
#print axioms centers_all
#print axioms fastBody
#print axioms allFast
#print axioms smallFast
#print axioms noisyFast
#print axioms calendarFast
#print axioms publicFamily
#print axioms coreFamily
#print axioms Guard.calendarGuard
#print axioms Guard.allow_iff
#print axioms Guard.calendarFamily
#print axioms Script.radixListing
#print axioms Script.guardedListing
#print axioms Emit.centerGates_ok
#print axioms Emit.centerGates_length

end
end ExpLUTSaved.KeyNet.Fast
