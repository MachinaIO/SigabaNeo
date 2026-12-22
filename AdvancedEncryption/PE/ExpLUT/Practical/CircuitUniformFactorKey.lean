import PE.ExpLUT.Practical.CircuitUniformHeader
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Param (Rotation Spectrum rootW init pins parse coins bits body body_correct install FrameP Pins)

open FinitePE ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.KeyNet (Run input work classicalRun)
open ExpLUTSaved.KeyNet.Indexed (run retryRun)
open Batch (Correct Kernel)
variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (z : BlockSampler.Initialized J.profile f)

def KeyBody (J : InputData p) (m u : ℕ) (ρ : Header J → Run p) :=
  ∀ {S : Type} {G : Ctx S} {K : S → PK p} {T : S → Trap p} {F : S → BP p}
    {w : S → List Bool} {R : S → Header J}, Spectrum J.data.precision G (fun t => (R t).rot) →
    Bank G (fun t => (R t).f) → Bank G (fun t => (R t).g) →
    PublicW p G K → TrapW p G T → DecNet.Program p G F → Bits G m w →
    Build G u (KeyW p) (fun t => ρ (R t) (F t) (K t) (T t) (w t))

variable {ρ : Header J → Run p}
@[macro_inline] def keyPlan (l : KeyBody J m u ρ) :
    Build (init m (input h).bits (Header.wire (J := J))) (work h u) (Encoded (keyCode h))
      (fun t => ((input h).get t.2.2.val).bind fun a => ρ t.1 a.2 a.1.1 a.1.2 t.2.1.val) := by
  apply Build.bind (parse Header.wire (DecNet.keyInput h)) (se _)
  intro D e x v
  obtain ⟨_,s,y,z,w,g⟩ := l ((Header.roots J m _).inc e)
    ((Header.first J m _).inc e) ((Header.second J m _).inc e) v.1.1 v.1.2 v.2 ((coins Header.wire).trans e)
  exact ⟨_,s,y,z,((parseq h).vec _).out w,g⟩

@[macro_inline] def key (l : KeyBody J m u ρ) := body (keyPlan h l)
def applyKey (m : ℕ) (k : Kernel) (d : Header J) :=
  install m (input h).bits (bits Header.wire d) k

theorem key_ok (l : KeyBody J m u ρ) (d : Header J) :
    Correct (applyKey h m (key h l) d) (ExpLUTSaved.KeyNet.stage h m (ρ d)) :=
  body_correct (S := ExpLUTSaved.KeyNet.stage h m (ρ d)) (keyPlan h l) d (fun _ => rfl)

def classical :
    KeyBody J (keyBits p) (bodyFee p J.data.precision) (fun d => classicalRun h (d.rot.valid d.z) d.g) := by
  intro S G K T F w R o bank bg
  let q := widths h z
  exact bodyR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) bank o bg

def indexed (a : Extension.Profile) (r : ℕ) :
    KeyBody J (Extension.allocated p r) (KeyNet.Indexed.work p J.data.precision a r)
      (fun d => run h (d.rot.valid d.z) a r) := by
  intro S G K T F w R o bank _ b t j d
  let q := widths h z
  apply KeyNet.Indexed.readKey h a (post := fun s v => (anchors h (R s).rot.profile
    (BlockSampler.generated J.profile (R s).f (R s).z) (K s) (T s) (F s) v).read) d
  intro D e x v y l
  exact anchorsR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) (bank.inc e) (o.inc e)
    ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t) ((bpParser h).stable e j) v l

def retried (a : Extension.Profile) (r : ℕ) :
    KeyBody J (ColumnRetry.allocation p r) (KeyNet.Indexed.retryWork p J.data.precision a r)
      (fun d => retryRun h (d.rot.valid d.z) a r) := by
  intro S G K T F w R o bank _ b t j d
  let q := widths h z
  apply KeyNet.Indexed.readKey h a (post := fun s v => (ColumnRetry.rows h (R s).rot.profile
    (BlockSampler.generated J.profile (R s).f (R s).z) r (F s) (K s) (T s) v).read) d
  intro D e x v y l
  exact retryR h q.1 q.2 (fun t => (R t).z) (fun t => (R t).rot.limits h z) (bank.inc e) (o.inc e)
    ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t) ((bpParser h).stable e j) v l

end ExpLUTSaved.Uniform.Variable
