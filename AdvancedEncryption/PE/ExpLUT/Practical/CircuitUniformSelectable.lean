import PE.ExpLUT.Practical.CircuitUniformRequestPins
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

def KeyBody (J : InputData p) (k m u : ℕ) (ρ : Request J k → Run p) :=
  ∀ {S : Type} {G : Ctx S} {K : S → PK p} {T : S → Trap p} {F : S → Pair p}
    {w : S → List Bool} {R : S → Request J k}, Spectrum J.data.precision G (fun t => (R t).rot) →
    Bank G (fun t => (R t).f) → Table G (fun t => (R t).spec) →
    PublicW p G K → TrapW p G T → Stored p G F → Bits G m w →
    Build G u (KeyW p) (fun t => ρ (R t) (F t) (K t) (T t) (w t))

variable {ρ : Request J k → Run p}
@[macro_inline] def keyPlan (l : KeyBody J k m u ρ) :
    Build (init m (input h).bits (Request.wire (J := J) (k := k))) (work h (initFee k+u)) (Encoded (keyCode h))
      (fun t => ((input h).get t.2.2.val).bind fun a => ρ t.1 (projection a.2) a.1.1 a.1.2 t.2.1.val) := by
  apply Build.bind (Param.parse Request.wire ((masterParser h).prod (regParser h))) (se _)
  intro D e x v
  obtain ⟨_,q,a⟩ := prepare ((Request.raw J k m (input h).bits).inc e)
  let f := ((masterParser h).prod (regParser h)).stable q.sub v
  let l' := e.trans q.sub
  obtain ⟨_,s,y,z,w,g⟩ := l ((Request.roots J k m _).inc l')
    ((Request.first J k m _).inc l') a f.1.1 f.1.2 (restoreBox f.2.2.2) ((Param.coins Request.wire).trans l')
  exact ⟨_,q.seq s,y,z,((parseq h).vec _).out w,g⟩

@[macro_inline] def key (l : KeyBody J k m u ρ) := body (keyPlan h l)
def applyKey (m : ℕ) (b : Kernel) (d : Request J k) :=
  install m (input h).bits (Param.bits Request.wire d) b

theorem key_ok (l : KeyBody J k m u ρ) (d : Request J k) :
    Correct (applyKey h m (key h l) d) (EndKey.stage h m (ρ d)) :=
  body_correct (S := EndKey.stage h m (ρ d)) (keyPlan h l) d (fun _ => rfl)

def indexed (k r : ℕ) :
    KeyBody J k (Extension.allocated p r) (totalCost p k r (anchorsFee p J.data.precision))
      (fun d => run h d.rot.profile (generated J.profile d.f d.z) d.spec.a r) := by
  intro S G K T F w R o bank v₀ b t j d
  let q := widths h z
  apply readKey h v₀ (post := fun s v => (anchors h (R s).rot.profile
    (BlockSampler.generated J.profile (R s).f (R s).z) (K s) (T s) (F s) v).read) d
  intro D e x v y l
  exact anchorsR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) (bank.inc e) (o.inc e)
    ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t) (stableStored e j) v l

def retried (k r : ℕ) :
    KeyBody J k (ColumnRetry.allocation p r) (totalCost p k 4 (attemptFee p J.data.precision r))
      (fun d => retryRun h d.rot.profile (generated J.profile d.f d.z) d.spec.a r) := by
  intro S G K T F w R o bank v₀ b t j d
  let q := widths h z
  apply readKey h v₀ (post := fun s v => (attempts h (R s).rot.profile
    (BlockSampler.generated J.profile (R s).f (R s).z) r (F s) (K s) (T s) v).read) d
  intro D e x v y l
  exact retryR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) (bank.inc e) (o.inc e)
    ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t) (stableStored e j) v l

end Adjustable
end ExpLUTSaved.Uniform
