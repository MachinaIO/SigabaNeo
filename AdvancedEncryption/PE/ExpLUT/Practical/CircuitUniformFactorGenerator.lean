import PE.ExpLUT.Practical.CircuitUniformFactorCalls
import PE.ExpLUT.Practical.CircuitUniformFactorStages

/-! All three public tables are decoded by composition on the machine.
The extension parameters and scalar sampler settings remain static. -/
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

open Param (once_pt both_pt book_pt)
open Turing Turing.MultiTapeTM ComputableTidilyInPolyTime Batch Batch.Macro
open FinitePE BlockSampler CoinLoader.Gates

abbrev Task := List Bool × List Bool × List Bool × Query
abbrev encTask := encPair encBits (encPair encBits (encPair encBits encQuery))

variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : Initialized J.profile f)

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

def setupCall (bs : List Bool) : Call :=
  (once (setupBits p) 0 (install (setupBits p) 0 bs (Setup.kernel h)),0)

def encCallFor (bs : List Bool) : Call :=
  let n := (ExpLUTSaved.EncNet.input h).bits
  (once (FinitePE.encBits p) n (install (FinitePE.encBits p) n bs (Encryption.kernel h)),0)

def concat (x : Task) := x.1 ++ (x.2.1 ++ x.2.2.1)
def active (x : Task) :=
  if x.2.2.2.2.1.1 then bits bankPins FinitePE.factors else x.2.2.1

def request (x : Task) : Call :=
  let m := x.2.2.2.1
  let s := x.2.2.2.2.1
  let r := x.2.2.2.2.2
  if m.1 then (if m.2 then single (Image.build (decFile h))
    else encCallFor h (active x))
  else if m.2 then
    (if s.1 then (if s.2 then rCall h a z (concat x) r else iCall h a z (concat x) r)
      else static h z (concat x))
  else setupCall h (active x)

theorem concat_pt : ComputableTidilyInPolyTime concat encTask encBits :=
  bitsAppend (by fun_prop) (bitsAppend (by fun_prop) (by fun_prop))

theorem active_pt : ComputableTidilyInPolyTime active encTask encBits := by
  have b : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.1) encTask encBool := by fun_prop
  exact b.cond (const _) (by fun_prop)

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

theorem request_pt : ComputableTidilyInPolyTime (request h a z) encTask encCall := by
  have b : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.1.1) encTask encBool := by fun_prop
  have d : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.1.2) encTask encBool := by fun_prop
  have e : ComputableTidilyInPolyTime (encCallFor h) encBits encCall :=
    prod (once_pt _ _ _) (const 0)
  have q : ComputableTidilyInPolyTime (setupCall h) encBits encCall :=
    prod (once_pt _ _ _) (const 0)
  unfold request
  exact b.cond
    (d.cond (const (single (Image.build (decFile h))))
      (e.comp active_pt))
    (d.cond (selection_pt h a z)
      (q.comp active_pt))

def generate (x : Task) := codeword (request h a z x)
theorem generate_pt : ComputableTidilyInPolyTime (generate h a z) encTask encBits :=
  gen_pt.comp (request_pt h a z)

theorem generator : Timed encTask (generate h a z) := timed (generate_pt h a z)

end ExpLUTSaved.Uniform.Variable
