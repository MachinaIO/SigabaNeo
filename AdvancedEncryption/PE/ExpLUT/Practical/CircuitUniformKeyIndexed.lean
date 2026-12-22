import PE.ExpLUT.Practical.CircuitUniformKeyRetry

/-! Physical implementations of indexed extension KeyGen and whole-column
retry KeyGen. Both use the same canonical decoder, positioned candidate
blocks and reserved anchor region. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}

namespace Indexed
def totalCost (p : Params) (k r u : ℕ) := extCost p k r+(u+checkedCost p+1)+1
def work (p : Params) (k : ℕ) (a : Extension.Profile) (r : ℕ) :=
  totalCost p (span a) r (anchorsCost p k)
def retryWork (p : Params) (k : ℕ) (a : Extension.Profile) (r : ℕ) :=
  totalCost p (span a) 4 (Retry.rowCost p k r)

open ExpLUTSaved.KeyNet.Indexed (run retryRun)
include h
@[macro_inline] def readKey (a : Extension.Profile) {g r : ℕ}
    {post : S → Key p → List Bool → Option (Fin p.W → Column p)}
    (d : Bits G (Extension.tapeBits (Extension.slots p) g r) c)
    (j : ∀ D, G ≼ₛ D → ∀ x, KeyW p D x → ∀ b, Bits D g b →
      Build D u (Vec p.W (Col p)) (fun t => post t (x t) (b t))) :
    Build G (totalCost p (span a) r u) (KeyW p) (fun t =>
      Extension.readKey a (Extension.encode p) (Extension.slots p) g r
        (fun v b => (post t (Extension.inflate p v) b).bind (checkedKey (Extension.inflate p v))) (c t)) := by
  simp only [Extension.readKey]
  apply Build.bind (slots h a g r d) sKey
  intro D e v x
  have l : Extension.slots p * Extension.width + g ≤ Extension.tapeBits (Extension.slots p) g r := by
    unfold Extension.tapeBits
    rw [Nat.succ_mul r]
    omega
  have w := inflate x
  apply Build.bind (j D e _ w _ ((sliced d _ l).up e)) sKey
  intro E i y b
  exact checkedNet h (sKey i w) b

include L W z
def indexedBody (a : Extension.Profile) (r : ℕ) :
    Body (Extension.allocated p r) (work p k a r) (run h z a r) := by
  intro S G K T F c b t w d
  apply readKey h a (post := fun s v => (anchors h J.profile (BlockSampler.generated J.profile f z)
    (K s) (T s) (F s) v).read) d
  intro D e x v y l
  exact anchorsNet h L W z ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t)
    ((bpParser h).stable e w) v l

def retryBody (a : Extension.Profile) (r : ℕ) :
    Body (ColumnRetry.allocation p r) (retryWork p k a r) (retryRun h z a r) := by
  intro S G K T F c b t w d
  apply readKey h a (post := fun s v => (ColumnRetry.rows h J.profile (BlockSampler.generated J.profile f z)
    r (F s) (K s) (T s) v).read) d
  intro D e x v y l
  exact Retry.retryRows h L W z ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t)
    ((bpParser h).stable e w) v l

def indexedFile (a : Extension.Profile) (r : ℕ) :
    File (Extension.allocated p r) (ExpLUTSaved.KeyNet.input h).bits
      (ExpLUTSaved.KeyNet.work h (work p k a r)) :=
  file h (indexedBody h L W z a r)

def retryFile (a : Extension.Profile) (r : ℕ) :
    File (ColumnRetry.allocation p r) (ExpLUTSaved.KeyNet.input h).bits
      (ExpLUTSaved.KeyNet.work h (retryWork p k a r)) :=
  file h (retryBody h L W z a r)

theorem indexed_valid (a : Extension.Profile) (r : ℕ) :
    Valid (Extension.indexedCore h J.profile (BlockSampler.generated J.profile f z) a r).keyGen
      (ExpLUTSaved.KeyNet.work h (ExpLUTSaved.KeyNet.Indexed.work p k a r))
      (indexedFile h L W z a r) := valid h (indexedBody h L W z a r)

theorem retry_valid (a : Extension.Profile) (r : ℕ) :
    Valid (ColumnRetry.core h J.profile (BlockSampler.generated J.profile f z) r a).keyGen
      (ExpLUTSaved.KeyNet.work h (ExpLUTSaved.KeyNet.Indexed.retryWork p k a r))
      (retryFile h L W z a r) := valid h (retryBody h L W z a r)

end Indexed
end
end ExpLUTSaved.Uniform.KeyNet
