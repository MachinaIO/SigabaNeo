import PE.ExpLUT.Practical.CircuitUniformProjectedBody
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
variable {m : ℕ} {f : BlockSampler.Factors} (z : BlockSampler.Initialized J.profile f)

def KeyBody (J : InputData p) (m u : ℕ) (ρ : Header J → Run p) :=
  ∀ {S : Type} {G : Ctx S} {K : S → PK p} {T : S → Trap p} {F : S → Pair p}
    {w : S → List Bool} {R : S → Header J}, Spectrum J.data.precision G (fun t => (R t).rot) →
    Bank G (fun t => (R t).f) → Bank G (fun t => (R t).g) →
    PublicW p G K → TrapW p G T → Stored p G F → Bits G m w →
    Build G u (KeyW p) (fun t => ρ (R t) (F t) (K t) (T t) (w t))

variable {ρ : Header J → Run p}
@[macro_inline] def keyPlan (l : KeyBody J m u ρ) :
    Build (init m (input h).bits (Header.wire (J := J))) (work h u) (Encoded (keyCode h))
      (fun t => ((input h).get t.2.2.val).bind fun a => ρ t.1 (projection a.2) a.1.1 a.1.2 t.2.1.val) := by
  apply Build.bind (Param.parse Header.wire ((masterParser h).prod (regParser h))) (se _)
  intro D e x v
  obtain ⟨_,s,y,z,w,g⟩ := l ((Header.roots J m _).inc e)
    ((Header.first J m _).inc e) ((Header.second J m _).inc e) v.1.1 v.1.2 (restoreBox v.2.2.2) ((Param.coins Header.wire).trans e)
  exact ⟨_,s,y,z,((parseq h).vec _).out w,g⟩

@[macro_inline] def key (l : KeyBody J m u ρ) := body (keyPlan h l)
def applyKey (m : ℕ) (k : Kernel) (d : Header J) :=
  install m (input h).bits (Param.bits Header.wire d) k

theorem key_ok (l : KeyBody J m u ρ) (d : Header J) :
    Correct (applyKey h m (key h l) d) (EndKey.stage h m (ρ d)) :=
  body_correct (S := EndKey.stage h m (ρ d)) (keyPlan h l) d (fun _ => rfl)

def classical :
    KeyBody J (keyBits p) (classicFee p J.data.precision) (fun d => classic h d.rot.profile (generated J.profile d.f d.z) d.g) := by
  intro S G K T F w R o bank bg
  let q := widths h z
  exact bodyR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) bank o bg

def indexed (a : Extension.Profile) (r : ℕ) :
    KeyBody J (Extension.allocated p r) (indexedFee p J.data.precision a r)
      (fun d => run h d.rot.profile (generated J.profile d.f d.z) a r) := by
  intro S G K T F w R o bank _ b t j d
  let q := widths h z
  apply KeyNet.Indexed.readKey h a (post := fun s v => (anchors h (R s).rot.profile
    (BlockSampler.generated J.profile (R s).f (R s).z) (K s) (T s) (F s) v).read) d
  intro D e x v y l
  exact anchorsR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) (bank.inc e) (o.inc e)
    ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t) (stableStored e j) v l

def retried (a : Extension.Profile) (r : ℕ) :
    KeyBody J (ColumnRetry.allocation p r) (retryFee p J.data.precision a r)
      (fun d => retryRun h d.rot.profile (generated J.profile d.f d.z) a r) := by
  intro S G K T F w R o bank _ b t j d
  let q := widths h z
  apply KeyNet.Indexed.readKey h a (post := fun s v => (attempts h (R s).rot.profile
    (BlockSampler.generated J.profile (R s).f (R s).z) r (F s) (K s) (T s) v).read) d
  intro D e x v y l
  exact retryR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) (bank.inc e) (o.inc e)
    ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t) (stableStored e j) v l

end EndKey
end ExpLUTSaved.Uniform.Depth
