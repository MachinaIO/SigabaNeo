import PE.ExpLUT.Practical.CircuitUniformFactorSetup
import PE.ExpLUT.Practical.CircuitUniformFactorEnc
/-! Public table fields for Setup and Enc. A single kernel for each
stage covers every assignment of the 4480 table bits. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open FinitePE BlockSampler Cslib SigabaNeo
open Param (FrameP)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {p : Params} (h : FinitePE.Fits p)

namespace Setup
def checkEmpty (m : ℕ) : Build (Param.init m 0 bankPins) 0 (fun _ _ => Unit)
    (fun t => unitCode.get t.2.2.val) := by
  refine ⟨_,.nil,?_,fun _ => (),(),?_⟩
  · have l : Known (Param.init m 0 bankPins) (fun t => decide (t.2.2.val.length = 0)) := by
      refine ⟨.cell m,by change m < m+0+1+70*64; omega,?_⟩
      change Param.source bankPins _ = _
      funext t
      simp [Param.source,EncNet.initial]
    convert l using 1
    funext t
    by_cases he : t.2.2.val = []
    · have e : unitCode.get [] = some () := Codec.get_enc _ ()
      simp [he,e]
    · have e : ¬ ∃ u, unitCode.code.enc u = t.2.2.val := fun ⟨_,v⟩ => he v.symm
      simp [Codec.get,e,he]
  · intro t k
    cases e : unitCode.get t.2.2.val with
    | none => simp [e] at k
    | some v => exact e.trans (congrArg some (Subsingleton.elim v ()))

def full : Build (Param.init (setupBits p) 0 bankPins) (0+work p+1) (Encoded (masterCode h))
    (fun t => (unitCode.get t.2.2.val).bind fun _ => FinitePE.setup p t.1 t.2.1.val) := by
  apply Build.bind (checkEmpty _) (se _)
  intro D e _ _
  exact plan h ((loadedBank _ _).inc e) ((Param.coins bankPins).trans e)

def kernel := Param.body (full h)

theorem correct (f : Factors) : Batch.Correct (update (setupBits p) 0 f (kernel h))
    (ExpLUTSaved.SetupNet.stage h f) :=
  Param.body_correct (S := ExpLUTSaved.SetupNet.stage h f) (full h) f (fun _ => rfl)

end Setup

namespace Encryption
open ExpLUTSaved.EncNet (input compute)
def work (h : FinitePE.Fits p) :=
  pkRead p + attrRead p + verifyCost (input h).bits + (rawCost p + bodyCost p + 1) + 1

def full : Build (Param.init (encBits p) (input h).bits bankPins) (work h) (Encoded (ctCode h))
    (fun t => compute h t.1 t.2) := by
  have pr : Parser (input h) (Both (PublicW (S := FrameP Factors (encBits p) (input h).bits) p)
      (Attributes p)) (pkRead p + attrRead p) := (publicParser h).prod (attrParser h)
  unfold compute
  apply Build.bind (Param.parse bankPins pr) (se _)
  intro D e a wa
  apply Build.bind (draw h ((loadedBank _ _).inc e) ((Param.coins bankPins).trans e)) (se _)
  intro K g z wz
  have w := pr.stable g wa
  apply Build.purePlan
  obtain ⟨_,p1,y⟩ := encryptPlan h w.1 wz.1 wz.2 w.2.1 w.2.2
  exact ⟨_,p1,(cipherParser h).out y⟩

def kernel := Param.body (full h)

theorem correct (f : Factors) : Batch.Correct
    (update (encBits p) (input h).bits f (kernel h)) (ExpLUTSaved.EncNet.stage h f) :=
  Param.body_correct (S := ExpLUTSaved.EncNet.stage h f) (full h) f
    (ExpLUTSaved.EncNet.computes h f)
end Encryption
end ExpLUTSaved.Uniform.Variable
