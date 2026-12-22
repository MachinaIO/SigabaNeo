import PE.ExpLUT.Practical.CircuitUniformKeyLink
/-! Public tape layout. Unary depth, signed spectral table, two factor
tables, stage and protocol selectors, unary extra/attempt count. -/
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

open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
open Param (once_pt book_pt both_pt)
open Variable (Task encTask concat concat_pt)

theorem static_pt : ComputableTidilyInPolyTime (static h z)
    encBits encCall :=
  prod (once_pt _ _ _) (const 0)

theorem index_pt : ComputableTidilyInPolyTime
    (fun x : List Bool × ℕ => iCall h a z x.1 x.2) (encPair encBits encUnary) encCall :=
  prod ((book_pt _ _ _ _).comp (by fun_prop)) (by fun_prop)

theorem retry_pt : ComputableTidilyInPolyTime
    (fun x : List Bool × ℕ => rCall h a z x.1 x.2) (encPair encBits encUnary) encCall := by
  have t : ComputableTidilyInPolyTime (fun x : List Bool × ℕ => x.2)
      (encPair encBits encUnary) encUnary := by fun_prop
  have b : ComputableTidilyInPolyTime (fun x : List Bool × ℕ => x.1)
      (encPair encBits encUnary) encBits := by fun_prop
  have y : ComputableTidilyInPolyTime (zeroCall h a z) encBits encCall :=
    prod (once_pt _ _ _) (const 0)
  have n : ComputableTidilyInPolyTime (fun x : List Bool × ℕ => pCall h a z x.1 (x.2-1))
      (encPair encBits encUnary) encCall :=
    prod ((both_pt _ _ _ _).comp b) (unary_sub.comp (prod t (const 1)))
  exact ite_decide (decide_eq' t (const 0)) (y.comp b) n

theorem selection_pt : ComputableTidilyInPolyTime
    (fun x : Task => if x.2.2.2.2.1.1 then
        (if x.2.2.2.2.1.2 then rCall h a z (concat x) x.2.2.2.2.2 else iCall h a z (concat x) x.2.2.2.2.2)
      else static h z (concat x)) encTask encCall := by
  have e : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.1) encTask encBool := by fun_prop
  have l : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.2) encTask encBool := by fun_prop
  have t : ComputableTidilyInPolyTime (fun x : Task => ((concat x),x.2.2.2.2.2))
      encTask (encPair encBits encUnary) := prod concat_pt (by fun_prop)
  have u : ComputableTidilyInPolyTime (fun x : Task => (concat x)) encTask encBits := concat_pt
  have p := e.cond (l.cond ((retry_pt h a z).comp t) ((index_pt h a z).comp t))
      ((static_pt h z).comp u)
  simp only [Function.comp_def] at p
  exact p

def selectCall (x : Task) :=
  if x.2.2.2.2.1.1 then
    (if x.2.2.2.2.1.2 then rCall h a z (concat x) x.2.2.2.2.2 else iCall h a z (concat x) x.2.2.2.2.2)
  else static h z (concat x)

def required (p : Params) (x : Task) :=
  if x.2.2.2.2.1.1 then
    (if x.2.2.2.2.1.2 then ColumnRetry.allocation p x.2.2.2.2.2 else Extension.allocated p x.2.2.2.2.2)
  else keyBits p

theorem required_pt (p : Params) : ComputableTidilyInPolyTime (required p) encTask encUnary := by
  have e : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.1) encTask encBool := by fun_prop
  have l : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.2) encTask encBool := by fun_prop
  unfold required ColumnRetry.allocation Extension.allocated Extension.tapeBits ColumnRetry.region
  exact e.cond (l.cond (by fun_prop) (by fun_prop)) (const _)

end EndKey
open Turing.MultiTapeTM ComputableTidilyInPolyTime

abbrev Task := ℕ × Variable.Task
abbrev encTask := encPair encUnary Variable.encTask
variable {J : KeyNet.InputData p} {f : BlockSampler.Factors} (a : Extension.Profile)
  (z : BlockSampler.Initialized J.profile f)

def key (x : Task) :=
  (View.scan h (master h)).link (EndKey.required p x.2) x.1 (EndKey.selectCall h a z x.2)
def generate (x : Task) :=
  let j := x.2.2.2.2.1
  if j.2 then
    (if j.1 then Final.generate h x.1 else key h a z x)
  else Variable.generate h a z x.2

theorem key_pt : ComputableTidilyInPolyTime (key h a z) encTask encBits := by
  have g : ComputableTidilyInPolyTime (fun x : Task => x.2) encTask Variable.encTask := by fun_prop
  exact (View.scan h (master h)).link_pt ((EndKey.required_pt p).comp g)
    (id'.comp (by fun_prop)) ((EndKey.selection_pt h a z).comp g)

theorem generate_pt : ComputableTidilyInPolyTime (generate h a z) encTask encBits := by
  have x : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.1) encTask encBool := by fun_prop
  have y : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.2) encTask encBool := by fun_prop
  exact y.cond (x.cond ((Final.generate_pt h).comp (by fun_prop)) (key_pt h a z))
    ((Variable.generate_pt h a z).comp (by fun_prop))

theorem generator : Timed encTask (generate h a z) := timed (generate_pt h a z)
end ExpLUTSaved.Uniform.Depth
