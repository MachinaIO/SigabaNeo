import PE.ExpLUT.Practical.CircuitUniformEncDraw
import PE.ExpLUT.Practical.CircuitUniformBody

/-! Physical encryption stage including canonical parsing and abort. The
gate proof covers every bit string, even longer than the FinitePE.core input bound. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

open BlockSampler CoinLoader.Gates Cslib.Probability

open ExpLUTSaved.EncNet (input work compute Inputs)
def plan (f : Factors) :
    Build (initial (encBits p) (input h).bits) (work h f) (Encoded (ctCode h)) (compute h f) := by
  have pr : Parser (input h) (Both (PublicW (S := Inputs h) p) (Attributes p))
      (pkRead p + attrRead p) := (publicParser h).prod (attrParser h)
  unfold compute
  apply Build.bind (parse pr) (se _)
  intro D e a wa
  apply Build.bind (drawFrame h f e) (se _)
  intro K g z wz
  have w := pr.stable g wa
  apply Build.purePlan
  obtain ⟨_,p1,y⟩ := encryptPlan h w.1 wz.1 wz.2 w.2.1 w.2.2
  exact ⟨_,p1,(cipherParser h).out y⟩

end
end ExpLUTSaved.Uniform.EncNet
