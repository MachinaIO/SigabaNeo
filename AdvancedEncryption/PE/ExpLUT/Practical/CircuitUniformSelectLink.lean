import PE.ExpLUT.Practical.CircuitUniformSelectCalls
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace Adjustable
open Depth
open Depth.EndKey (Run input projection anchors attempts anchorsR retryR classic run retryRun work anchorsFee attemptFee)
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

open Param (Rotation Spectrum)
open Variable (Bank Header)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
variable {J : InputData p} {k : ℕ}

open Param (init pins install body body_correct)
variable {m : ℕ} {f : BlockSampler.Factors} (z : BlockSampler.Initialized J.profile f)

open Depth.EndKey (project_key index_eq retry_eq)
variable (H : FinitePE.Fits (atDepth p t)) (d : Request J k)
local notation "P" => resized (p := p) (t := t) H d.rot.profile
local notation "D" => shifted (generated J.profile d.f d.z) t
local notation "B" => Param.bits Request.wire d

theorem indexed_ok (r : ℕ) (x w : List Bool) (u : w.length = Extension.allocated p r) :
    eval x (Assembler.decode ((View.scan h (master h)).link (Extension.allocated p r) t
      (iCall h z k B r))).gates w =
      (Extension.indexedCore H P D d.spec.a r).keyGen.eval x w := by
  let g : (PK p × Trap p) × ProgramAt p t → List Bool → Option (Key p) :=
    fun s => Extension.key (p := atDepth p t) H P D s.2 s.1.1 s.1.2 d.spec.a r
  exact project_key (t := t) h (iCall_ok h z d r) g
    (fun K T F => index_eq h H d.rot.profile (generated J.profile d.f d.z) K T F d.spec.a r) x w u

theorem retry_ok (r : ℕ) (x w : List Bool) (u : w.length = ColumnRetry.allocation p r) :
    eval x (Assembler.decode ((View.scan h (master h)).link (ColumnRetry.allocation p r) t
      (rCall h z k B r))).gates w =
      (ColumnRetry.core H P D r d.spec.a).keyGen.eval x w := by
  let g : (PK p × Trap p) × ProgramAt p t → List Bool → Option (Key p) :=
    fun s => ColumnRetry.key (p := atDepth p t) H P D r s.2 s.1.1 s.1.2 d.spec.a
  exact project_key (t := t) h (rCall_ok h z d r) g
    (fun K T F => retry_eq h H d.rot.profile (generated J.profile d.f d.z) K T F d.spec.a r) x w u

end Adjustable
end ExpLUTSaved.Uniform
