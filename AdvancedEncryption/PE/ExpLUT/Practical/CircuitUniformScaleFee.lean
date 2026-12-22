import PE.ExpLUT.Practical.CircuitUniformCenterWords
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open ExpLUTSaved.Uniform.KeyNet
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {D : S → Setting J}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)

variable {b : ℕ}
def digitCostAll (p : Params) (b k m : ℕ) :=
  centerG p k m + sampleCost b (stepWidth p k m) k

theorem digitMono (e : m ≤ n) : digitCostAll p b k m ≤ digitCostAll p b k n := by
  dsimp only [digitCostAll,sampleCost,coordK,baseCost,offsetK,outK,stepWidth,centerG,remCost,
    remWidth,remMax,liftCost,liftWidth,mulWeight,sumI,addI,diffI,subN,quoI,
    binaryI,divN,bitN,cmpN,mulI,toMod]
  gcongr

def transcriptCost (p : Params) (b k : ℕ) := p.n*p.tau*(digitCostAll p b k (transcriptWidth p k)+1)
def condUnit (p : Params) (b k : ℕ) := centerCost p k+
  (sampleCost b (centerWidth p k) k+(0+toMod (outK (centerWidth p k) k) (SetupNet.small p)))
def condCost (p : Params) (b k : ℕ) := rows (Fintype.card (Coordinate p)) (condUnit p b k)
def perturbFee (p : Params) (b k : ℕ) := seedCost p k+condCost p b k+1
def columnFee (p : Params) (b k : ℕ) :=
  perturbFee p b k+(syndromeCost p+(transcriptCost p b k+finalCost p k))+1
def readFee (p : Params) (b k r : ℕ) :=
  KeyNet.firstCost r (columnFee p b k+checkCost p p.mB+1) (KeyNet.selectCost p)
def anchorCharge (p : Params) (b k : ℕ) := rows p.W (targetCost p+columnFee p b k)
def retryCharge (p : Params) (b k r : ℕ) := rows p.W (targetCost p+readFee p b k r)
def classicCharge (p : Params) (b k : ℕ) := Variable.extensionFee p+(anchorCharge p b k+checkedCost p+1)+1
def probeCharge (p : Params) (b k : ℕ) :=
  targetCost p+(columnFee p b k+checkCost p p.mB+1)+1+1
end
end ExpLUTSaved.Uniform.Calibrated
