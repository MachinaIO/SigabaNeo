import PE.ExpLUT.Practical.CircuitUniformCalibratedColumn
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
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

open Depth Depth.EndKey
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

open Variable (Bank Header)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
variable {J : InputData p} {k : ℕ}

variable {R : S → Setting J} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  {A : S → Input p}
  (bounds : ∀ t, Limits (R t).profile k)
variable {K : S → PK p} {T : S → Trap p} {F : S → Pair p} {X : S → Key p}
include h L bounds

include W
def anchorsR (o : Wires k G R) (a : PublicW p G K) (t : TrapW p G T) (w : Stored p G F)
    (x : KeyW p G X) (d : Bits G (p.W*columnBits p) c) :
    Build G (anchorCharge p J.data.bits k) (Vec p.W (Col p)) (fun s =>
      (anchors h (R s).profile (BlockSampler.generated (R s).profile (R s).bank (R s).z) (K s) (T s) (F s) (X s)).read (c s)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold EndKey.anchors
  apply drawFin scol d
  intro i D e m u
  obtain ⟨_,s,y⟩ := EndKey.targetNet h a t w x i D e
  exact before s (preimageR h L W bounds (o.inc (e.trans s.sub)) y (u.up s.sub))

def retryR (o : Wires k G R) (a : PublicW p G K) (t : TrapW p G T) (w : Stored p G F)
    (x : KeyW p G X) (d : Bits G (ColumnRetry.region p r) c) :
    Build G (retryCharge p J.data.bits k r) (Vec p.W (Col p)) (fun s =>
      (attempts h (R s).profile (BlockSampler.generated (R s).profile (R s).bank (R s).z) r (F s) (K s) (T s) (X s)).read (c s)) := by
  unfold attempts
  apply drawFin scol d
  intro i D e m u
  obtain ⟨_,s,y⟩ := EndKey.targetNet h a t w x i D e
  exact before s (readR h L W bounds (o.inc (e.trans s.sub)) y (u.up s.sub))

variable {g : S → BlockSampler.Factors}
def bodyR (o : Wires k G R) (b : Bank G g)
    (a : PublicW p G K) (t : TrapW p G T) (w : Stored p G F)
    (d : Bits G (keyBits p) c) :
    Build G (classicCharge p J.data.bits k) (KeyW p) (fun s =>
      classic h (R s).profile (BlockSampler.generated (R s).profile (R s).bank (R s).z) (g s) (F s) (K s) (T s) (c s)) := by
  simp only [EndKey.classic,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead]
  apply Build.bind (Variable.extensionNet h b (takeBits d (Nat.le_add_right _ _))) sKey
  intro D e v x
  apply Build.bind (anchorsR h L W bounds (o.inc e) ((publicParser h).stable e a) (sv _ (sv _ (sv _ sz)) e t)
    (stableStored e w) x ((dropBits d (n := extension p*p.n*db) rfl).up e)) sKey
  intro E i y l
  exact checkedNet h (sKey i x) l

end ExpLUTSaved.Uniform.Calibrated
