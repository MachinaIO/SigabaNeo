import PE.ExpLUT.Practical.CircuitUniformEmit
import PE.ExpLUT.Practical.CircuitUniformEnc
import PE.ExpLUT.Practical.CircuitUniformDec

/-! Generate all wires and truth tables for three stages directly from the
public parameters and integer factors. Setup also checks the empty input
format, so its proof covers input lengths outside the stage bound. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.EncNet (Frame)
open FinitePE BlockSampler
variable {p : Params} (h : FinitePE.Fits p)

namespace SetupNet
def unitParse (m : ℕ) :
    Build (EncNet.initial m 0) 0 (fun _ _ => Unit) (fun t => unitCode.get t.2.val) := by
  refine ⟨_,.nil,?_,fun _ => (),(),?_⟩
  · have l : Known (EncNet.initial m 0) (fun t => decide (t.2.val.length = 0)) :=
      ⟨.cell (m+0),Nat.lt_succ_self _,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    convert l using 1
    funext t
    by_cases he : t.2.val = []
    · have e : unitCode.get [] = some () := Codec.get_enc _ ()
      simp [he,e]
    · have e : ¬ ∃ u, unitCode.code.enc u = t.2.val := fun ⟨_,v⟩ => he v.symm
      simp [Codec.get,e,he]
  · intro t h
    cases h' : unitCode.get t.2.val with
    | none => simp [h'] at h
    | some v => exact h'.trans (congrArg some (Subsingleton.elim v ()))

def full (f : Factors) :
    Build (EncNet.initial (setupBits p) 0) (0+work p f+1) (Encoded (masterCode h))
      (fun t => (unitCode.get t.2.val).bind fun _ => FinitePE.setup p f t.1.val) := by
  apply Build.bind (unitParse _) (se _)
  intro D e _ _
  exact plan h f (EncNet.coins.trans e)
end SetupNet

def setupFile (f : Factors) : File (setupBits p) 0 (0+SetupNet.work p f+1) :=
  emit (SetupNet.full h f)

def encFile (f : Factors) : File (encBits p) (ExpLUTSaved.EncNet.input h).bits
    (ExpLUTSaved.EncNet.work h f) :=
  emit (EncNet.plan h f)

def decFile : File 0 (ExpLUTSaved.DecNet.input h).bits (ExpLUTSaved.DecNet.work h) :=
  emit (DecNet.plan h)

theorem setup_valid (f : Factors) :
    Valid (ExpLUTSaved.SetupNet.stage h f) (0+ExpLUTSaved.SetupNet.work p f+1) (setupFile h f) :=
  emit_valid (s := ExpLUTSaved.SetupNet.stage h f) (SetupNet.full h f) rfl (fun _ => rfl)

theorem enc_valid (f : Factors) :
    Valid (ExpLUTSaved.EncNet.stage h f) (ExpLUTSaved.EncNet.work h f) (encFile h f) :=
  emit_valid (s := ExpLUTSaved.EncNet.stage h f) (EncNet.plan h f) rfl (ExpLUTSaved.EncNet.computes h f)

theorem dec_valid :
    Valid (ExpLUTSaved.DecNet.stage h) (ExpLUTSaved.DecNet.work h) (decFile h) :=
  emit_valid (s := ExpLUTSaved.DecNet.stage h) (DecNet.plan h) rfl (fun _ => rfl)

theorem enc_size (f : Factors) : ExpLUTSaved.EncNet.Size h f (enc_valid h f).circuit := by
  have v := (enc_valid h f).complete
  exact ⟨v.cellCount,v.gateBound,v.cost,v.words⟩

theorem dec_size : ExpLUTSaved.DecNet.Size h (dec_valid h).circuit := by
  have v := (dec_valid h).complete
  exact ⟨v.cellCount,v.gateBound,v.cost,v.words⟩

end ExpLUTSaved.Uniform
