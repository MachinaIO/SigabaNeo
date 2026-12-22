import PE.ExpLUT.Practical.CircuitUniformDecrypt

/-! The complete deterministic core Dec stage on arbitrary physical inputs. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

open BlockSampler CoinLoader.Gates Cslib.Probability

open ExpLUTSaved.DecNet (input work compute)
def plan :
    Build (initial 0 (input h).bits) (work h) (Encoded bit) (compute h) := by
  unfold compute
  apply Build.bind (parse (decInput h)) (se _)
  intro D _ a w
  apply Build.purePlan
  obtain ⟨_,r,v⟩ := decryptNet h w.1.1 w.1.2.2 w.1.2.1 w.2 D (Sub.refl _)
  exact ⟨_,r,bitParser.out v⟩

end
end ExpLUTSaved.Uniform.DecNet
