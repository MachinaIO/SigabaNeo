import PE.ExpLUT.Practical.Reliability.CalendarMaterial
import PE.ExpLUT.Practical.Reliability.CalendarSetup
import PE.ExpLUT.Practical.Reliability.CalendarEnc

/-! Setup and encryption use the same index arithmetic and ring operations for both packet schedulers. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Queued
set_option maxRecDepth 2400
variable (l : List Packet)

def setup := Load.setupFrom
  (fun i => noiseDraw l (i*noise) calendar.q calendar.sigmaT none)
  (fun i => publicDraw l (left+i*narrowWords) calendar.q calendar.qPrimes)
  (fun i => publicDraw l (left+i*narrowWords) calendar.Q (calendar.qPrimes ++ calendar.pPrimes))

theorem setup_eq : setup l = Load.setup l := by
  simp only [setup,noise_eq,public_eq]
  rfl

def encrypt := Load.encryptFrom (secret l)
  (fun i => noiseDraw l (errors+i*noise) calendar.q calendar.sigmaChi (some calendar.errorCutoff))
  (fun i => noiseDraw l (errors+i*noise) calendar.Q calendar.sigmaChi (some calendar.errorCutoff))

theorem encrypt_eq : encrypt l = Load.encryptStore l := by
  simp only [encrypt,noise_eq,secret_eq]
  rfl

#print axioms setup_eq
#print axioms encrypt_eq
end Queued

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
