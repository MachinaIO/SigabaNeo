import PE.ExpLUT.Practical.CircuitUniformFactorColumn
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

open Param (Rotation Spectrum)
open FinitePE ExpLUTSaved.Uniform.Moving ExpLUTSaved.Uniform.DecNet
variable {Wgt : S → BlockSampler.Factors} {R : S → Rotation J} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : ∀ t, BlockSampler.Initialized J.profile (Wgt t)) {A : S → Input p}
  (bounds : ∀ t, Limits (R t).profile k)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
include h

open ExpLUTSaved.Uniform.SetupNet (small)

def extensionFee (p : Params) :=
  rows p.keyLength (rows p.n (polyFee (noise p factors) (small p)))
def bodyFee (p : Params) (k : ℕ) :=
  extensionFee p+(anchorsCost p k+checkedCost p+1)+1

variable {g : S → BlockSampler.Factors}
def extensionNet (b : Bank G g) (d : Bits G (extension p*p.n*db) c) :
    Build G (extensionFee p) (KeyW p) (fun t => (extensionDraw p (g t)).read (c t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply collect (sv _ sz)
  intro j D e
  by_cases l : j.val < p.W*p.mB
  · simp only [ite_eq_left l]
    exact Build.ret (fun _ => zc 0)
  simp only [ite_eq_right l]
  apply Variable.noisePoly (noise p factors) (b.inc e) h.qBits (d.up e)
  have a : j.val-p.W*p.mB < extension p := by unfold extension; omega
  have b := Nat.mul_le_mul_right db (Nat.mul_le_mul_right p.n a)
  rw [Nat.succ_mul,Nat.add_mul] at b
  exact fun _ => b

include L W z bounds
def bodyR (bank : Bank G Wgt) (o : Spectrum k G R) (b : Bank G g)
    (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (d : Bits G (keyBits p) c) :
    Build G (bodyFee p k) (KeyW p) (fun s =>
      keyGen h (R s).profile (g s) (BlockSampler.generated J.profile (Wgt s) (z s)) (F s) (K s) (T s) (c s)) := by
  simp only [keyGen,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead]
  apply Build.bind (Variable.extensionNet h b (takeBits d (Nat.le_add_right _ _))) sKey
  intro D e v x
  apply Build.bind (anchorsR h L W z bounds (bank.inc e) (o.inc e) ((publicParser h).stable e a) (sv _ (sv _ (sv _ sz)) e t)
    ((bpParser h).stable e w) x ((dropBits d (n := extension p*p.n*db) rfl).up e)) sKey
  intro E i y l
  exact checkedNet h (sKey i x) l

end ExpLUTSaved.Uniform.Variable
