import PE.ExpLUT.Practical.CircuitUniformArchitecture

/-! The same transition rule applies across different architectures.
A public shape is produced by the typed circuit compiler. The single
machine performs parameter generation, relocation, loop expansion,
length checking, and linking to the stage selected on its tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}
variable {a b c d i j m n r u v : A → ℕ}

open Depth (View master cipher)
open Depth.EndKey (input run retryRun)
open BlockSampler
open Adjustable (totalCost)
open Calibrated (key basic indexed retried pickTest rowTest anchorCharge retryCharge classicCharge)
variable {p : Params} {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ)

variable {k t : ℕ}

def source (t : ℕ) (d : Calibrated.Request J k) (q : Query) : Source :=
  (shape h z k,Calibrated.input t d q)

theorem implements (H : FinitePE.Fits (Depth.atDepth p t)) (d : Calibrated.Request J k) (q : Query) :
    Assembler.Implements (compile (source h z t d q)) (Calibrated.target H d q) := by
  rw [compile,source]
  dsimp only
  rw [shape_eq]
  exact Calibrated.implements h z H d q

def raw (t : ℕ) (d : Calibrated.Request J k) (g r : ℚ) (i : ℕ) (q : Query) : Raw :=
  ((shape h z k,RationalTape.describe p J.data.bits k),RationalTape.input g r i t d q)

theorem raw_eq (d : Calibrated.Request J k) (g r : ℚ) (i : ℕ) (q : Query) :
    generate (raw h z t d g r i q) =
      RationalTape.generate h z k (RationalTape.input g r i t d q) := by
  exact shape_eq h z k _

theorem raw_ok (H : FinitePE.Fits (Depth.atDepth p t)) (d : Calibrated.Request J k)
    {g r : ℚ} {i m : ℕ} (e : d.r.source.data = Tables.data p i g r m) (q : Query) :
    Assembler.Implements (generate (raw h z t d g r i q)) (Calibrated.target H d q) := by
  rw [raw_eq]
  exact RationalTape.implements h z H d e q

end ExpLUTSaved.Uniform.Portable
