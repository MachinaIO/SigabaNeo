import PE.ExpLUT.Practical.CircuitUniformCoherence
/-! KeyGen for unbounded depth in all three protocols. -/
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

open Param (Rotation Spectrum)
open Variable (Bank Header)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
variable {J : InputData p} {k : ℕ}

open Param (init pins install body body_correct)
variable {m : ℕ} {f : BlockSampler.Factors}
open Batch.Rows (Elem ext pos size loc ext_pick pos_1 pos_pick ext_best)
open Batch (Flags Tests schedule schedule_run best best_block slice_block)
open Cslib.Probability
variable (a : Extension.Profile) (z : BlockSampler.Initialized J.profile f)

variable (H : FinitePE.Fits (atDepth p t)) (d : Header J)

theorem project_key {n : ℕ} {ρ : Run p} {c : Batch.Call}
    (l : View.Uses h (master h) (stage h n ρ) c)
    (f : (PK p × Trap p) × ProgramAt p t → List Bool → Option (Key p))
    (e : ∀ (K : PK p) (T : Trap p) (F : ProgramAt p t),
      ρ (projection (images F K 0)) K T = f ((K,T),F))
    (x w : List Bool) (u : w.length = n) :
    eval x (Assembler.decode ((View.scan h (master h)).link n t c)).gates w =
      (FinitePE.stage (View.external (master h) t) (keyCode h) n f).eval x w := by
  refine View.project h (master h) l (keyCode h) f ?_ x w u
  intro v F y _
  change (FinitePE.stage (input h) (keyCode h) n (fun t => ρ (projection t.2) t.1.1 t.1.2)).eval
    ((input h).code.enc (v,images F v.1 0)) y = _
  rw [stage_eval]
  exact congrArg (keyCode h).put (congrFun (e v.1 v.2 F) y)

local notation "P" => resized (p := p) (t := t) H d.rot.profile
local notation "D" => shifted (generated J.profile d.f d.z) t
local notation "B" => Param.bits Header.wire d

theorem core_ok (x w : List Bool) (u : w.length = keyBits p) :
    eval x (Assembler.decode ((View.scan h (master h)).link (keyBits p) t (static h z B))).gates w =
      (FinitePE.core H P d.g D).keyGen.eval x w := by
  let g : (PK p × Trap p) × ProgramAt p t → List Bool → Option (Key p) :=
    fun s => keyGen (p := atDepth p t) H P d.g D s.2 s.1.1 s.1.2
  exact project_key (t := t) h (static_ok h z d) g
    (fun K T F => classic_eq h H d.rot.profile (generated J.profile d.f d.z) K T F d.g) x w u

theorem indexed_ok (r : ℕ) (x w : List Bool) (u : w.length = Extension.allocated p r) :
    eval x (Assembler.decode ((View.scan h (master h)).link (Extension.allocated p r) t
      (iCall h a z B r))).gates w =
      (Extension.indexedCore H P D a r).keyGen.eval x w := by
  let g : (PK p × Trap p) × ProgramAt p t → List Bool → Option (Key p) :=
    fun s => Extension.key (p := atDepth p t) H P D s.2 s.1.1 s.1.2 a r
  exact project_key (t := t) h (iCall_ok h a z d r) g
    (fun K T F => index_eq h H d.rot.profile (generated J.profile d.f d.z) K T F a r) x w u

theorem retry_ok (r : ℕ) (x w : List Bool) (u : w.length = ColumnRetry.allocation p r) :
    eval x (Assembler.decode ((View.scan h (master h)).link (ColumnRetry.allocation p r) t
      (rCall h a z B r))).gates w =
      (ColumnRetry.core H P D r a).keyGen.eval x w := by
  let g : (PK p × Trap p) × ProgramAt p t → List Bool → Option (Key p) :=
    fun s => ColumnRetry.key (p := atDepth p t) H P D r s.2 s.1.1 s.1.2 a
  exact project_key (t := t) h (rCall_ok h a z d r) g
    (fun K T F => retry_eq h H d.rot.profile (generated J.profile d.f d.z) K T F a r) x w u

end EndKey
end ExpLUTSaved.Uniform.Depth
