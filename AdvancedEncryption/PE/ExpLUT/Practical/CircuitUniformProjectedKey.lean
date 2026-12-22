import PE.ExpLUT.Practical.CircuitUniformProjectedTarget
import PE.ExpLUT.Practical.CircuitUniformSamplerResize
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

abbrev Fields (p : Params) := (PK p × Trap p) × Reg p
abbrev Run (p : Params) := Pair p → PK p → Trap p → List Bool → Option (Key p)
def input := View.compressed h (master h)
def projection (v : Reg p) := expandBox v.2.2

noncomputable section
def stage (m : ℕ) (ρ : Run p) :=
  FinitePE.stage (input h) (keyCode h) m (fun t => ρ (projection t.2) t.1.1 t.1.2)
variable (P : Profile p) (D : BlockSampler.Tables p)

def anchors (K : PK p) (T : Trap p) (A : Pair p) (v : Key p) :=
  let _ : NeZero p.q := ⟨h.hq.ne'⟩
  FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm) (columnBits p)
    fun i => (FiniteSampler.column (target K T A v i) P D).read

def attempts (r : ℕ) (A : Pair p) (K : PK p) (T : Trap p) (v : Key p) :=
  FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm) (r*columnBits p)
    fun i => ColumnRetry.read h P D r (target K T A v i)

def classic (f : Factors) : Run p := fun A K T =>
  ((extensionDraw p f).attempt (p.W*columnBits p) fun v w =>
    ((anchors h P D K T A v).read w).bind (checkedKey v)).read

def finish (A : Pair p) (K : PK p) (T : Trap p)
    (u : Fin (Extension.slots p) → ZMod p.q) (w : List Bool) :=
  let v := Extension.inflate p u
  ((anchors h P D K T A v).read w).bind (checkedKey v)

def run (a : Extension.Profile) (r : ℕ) : Run p := fun A K T =>
  Extension.readKey a (Extension.encode p) (Extension.slots p) (Extension.gap p) r (finish h P D A K T)

def retryRun (a : Extension.Profile) (r : ℕ) : Run p := fun A K T =>
  Extension.readKey a (Extension.encode p) (Extension.slots p) (ColumnRetry.region p r) 4
    fun u w =>
      let v := Extension.inflate p u
      ((attempts h P D r A K T v).read w).bind (checkedKey v)

end

def anchorsFee (p : Params) (k : ℕ) := rows p.W (targetCost p+columnCost p k)
def attemptFee (p : Params) (k r : ℕ) := rows p.W (targetCost p+Retry.readCost p k r)
def classicFee (p : Params) (k : ℕ) := Variable.extensionFee p+(anchorsFee p k+checkedCost p+1)+1
def indexedFee (p : Params) (k : ℕ) (a : Extension.Profile) (r : ℕ) :=
  KeyNet.Indexed.totalCost p (KeyNet.Indexed.span a) r (anchorsFee p k)
def retryFee (p : Params) (k : ℕ) (a : Extension.Profile) (r : ℕ) :=
  KeyNet.Indexed.totalCost p (KeyNet.Indexed.span a) 4 (attemptFee p k r)
def work (h : FinitePE.Fits p) (u : ℕ) :=
  pkRead p+p.mBar*(p.tau*qRead p)+regCost p+verifyCost (input h).bits+u+1

end EndKey
end ExpLUTSaved.Uniform.Depth
