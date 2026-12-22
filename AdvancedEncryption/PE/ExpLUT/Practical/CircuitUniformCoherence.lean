import PE.ExpLUT.Practical.CircuitUniformProjectedCalls
/-! The shared kernel and the resized source program sample the same
preimages at the same physical offsets on every coin tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace EndKey
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

variable (H : FinitePE.Fits (atDepth p t)) (P : Profile p) (D : BlockSampler.Tables p)
  (K : PK p) (T : Trap p) (F : ProgramAt p t) (v : Key p)
local notation "A" => projection (images F K 0)

theorem one_eq (i : Fin p.W) :
    (FiniteSampler.column (target K T A v i) P D).read =
      (FiniteSampler.column (FinitePE.target (p := atDepth p t) K T F v i)
        (resized H P) (shifted D t)).read := by
  rw [←column_eq H P D (target K T A v i)]
  rw [show convertInput (target K T A v i) t = _ from real_target K T F v i]

theorem anchors_eq :
    anchors h P D K T A v =
      FinitePE.anchors H (resized H P) (shifted D t) K T F v := by
  exact congrArg (FiniteSampler.Draw.rows (α := Column p)
    (finCongr (Fintype.card_fin p.W).symm) (columnBits p)) (funext (one_eq H P D K T F v))

theorem trial_eq (r : ℕ) (i : Fin p.W) :
    ColumnRetry.read h P D r (target K T A v i) =
      ColumnRetry.read H (resized H P) (shifted D t) r
        (FinitePE.target (p := atDepth p t) K T F v i) := by
  unfold ColumnRetry.read
  dsimp only
  rw [one_eq H P D K T F v i]
  rfl

theorem attempts_eq (r : ℕ) :
    attempts h P D r A K T v =
      ColumnRetry.rows H (resized H P) (shifted D t) r F K T v := by
  exact congrArg (FiniteSampler.Draw.rows (α := Column p)
    (finCongr (Fintype.card_fin p.W).symm) (r*columnBits p)) (funext (trial_eq h H P D K T F v r))

theorem classic_eq (g : Factors) :
    classic h P D g A K T = keyGen H (resized H P) g (shifted D t) F K T := by
  let finish := fun f : Key p → FiniteSampler.Draw (Option (Fin p.W → Column p)) =>
    ((extensionDraw p g).attempt (p.W*columnBits p) fun u w =>
      ((f u).read w).bind (checkedKey u)).read
  exact congrArg finish (funext (anchors_eq h H P D K T F))

theorem index_eq (a : Extension.Profile) (r : ℕ) :
    run h P D a r A K T = Extension.key H (resized H P) (shifted D t) F K T a r := by
  apply congrArg (Extension.readKey (β := Key p) a (Extension.encode p)
    (Extension.slots p) (Extension.gap p) r)
  funext u w
  unfold finish
  dsimp only
  rw [anchors_eq h H P D K T F]; rfl

theorem retry_eq (a : Extension.Profile) (r : ℕ) :
    retryRun h P D a r A K T = ColumnRetry.key H (resized H P) (shifted D t) r F K T a := by
  apply congrArg (Extension.readKey (β := Key p) a (Extension.encode p)
    (Extension.slots p) (ColumnRetry.region p r) 4)
  funext u w
  dsimp only
  rw [attempts_eq h H P D K T F]; rfl

end EndKey
end ExpLUTSaved.Uniform.Depth
