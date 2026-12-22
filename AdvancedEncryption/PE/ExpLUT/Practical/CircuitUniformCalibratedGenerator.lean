import PE.ExpLUT.Practical.CircuitUniformCalibratedLink
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 450000
set_option maxRecDepth 6000

namespace Calibrated
open Batch FinitePE BlockSampler
open Depth (atDepth)
open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
open Param (once_pt both_pt)
variable {p : Params} {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ) {t : ℕ}

theorem index_pt : ComputableTidilyInPolyTime
    (fun x : List Bool × ℕ => iCall h z k x.1 x.2) (encPair encBits encUnary) encCall :=
  prod ((both_pt _ _ _ _).comp (by fun_prop)) (by fun_prop)

theorem retry_pt : ComputableTidilyInPolyTime
    (fun x : List Bool × ℕ => rCall h z k x.1 x.2) (encPair encBits encUnary) encCall := by
  have t : ComputableTidilyInPolyTime (fun x : List Bool × ℕ => x.2)
      (encPair encBits encUnary) encUnary := by fun_prop
  have b : ComputableTidilyInPolyTime (fun x : List Bool × ℕ => x.1)
      (encPair encBits encUnary) encBits := by fun_prop
  have y : ComputableTidilyInPolyTime (zeroCall h z k) encBits encCall :=
    prod (once_pt _ _ _) (const 0)
  have n : ComputableTidilyInPolyTime (fun x : List Bool × ℕ => pCall h z k x.1 (x.2-1))
      (encPair encBits encUnary) encCall :=
    prod ((both_pt _ _ _ _).comp b) (unary_sub.comp (prod t (const 1)))
  exact ite_decide (decide_eq' t (const 0)) (y.comp b) n

abbrev Task := Depth.Task
abbrev encTask := Depth.encTask
open Variable (concat concat_pt)
theorem base_pt : ComputableTidilyInPolyTime (baseCall h z k) encBits encCall :=
  prod (once_pt _ _ _) (const 0)

theorem selection_pt : ComputableTidilyInPolyTime
    (fun x : Variable.Task => if x.2.2.2.2.1.1 then
        (if x.2.2.2.2.1.2 then rCall h z k (concat x) x.2.2.2.2.2 else iCall h z k (concat x) x.2.2.2.2.2)
      else baseCall h z k (concat x)) Variable.encTask encCall := by
  have e : ComputableTidilyInPolyTime (fun x : Variable.Task => x.2.2.2.2.1.1) Variable.encTask encBool := by fun_prop
  have l : ComputableTidilyInPolyTime (fun x : Variable.Task => x.2.2.2.2.1.2) Variable.encTask encBool := by fun_prop
  have t : ComputableTidilyInPolyTime (fun x : Variable.Task => ((concat x),x.2.2.2.2.2))
      Variable.encTask (encPair encBits encUnary) := prod concat_pt (by fun_prop)
  have u : ComputableTidilyInPolyTime (fun x : Variable.Task => (concat x)) Variable.encTask encBits := concat_pt
  have p := e.cond (l.cond ((retry_pt h z k).comp t) ((index_pt h z k).comp t))
      ((base_pt h z k).comp u)
  simp only [Function.comp_def] at p
  exact p

def selectCall (x : Variable.Task) :=
  if x.2.2.2.2.1.1 then
    (if x.2.2.2.2.1.2 then rCall h z k (concat x) x.2.2.2.2.2 else iCall h z k (concat x) x.2.2.2.2.2)
  else baseCall h z k (concat x)

def linkKey (x : Task) :=
  (Depth.View.scan h (Depth.master h)).link (Depth.EndKey.required p x.2) x.1 (selectCall h z k x.2)
def generate (x : Task) :=
  let j := x.2.2.2.2.1
  if j.2 then
    (if j.1 then Depth.Final.generate h x.1 else linkKey h z k x)
  else Variable.generate h ⟨0,0,0⟩ z x.2

theorem key_pt : ComputableTidilyInPolyTime (linkKey h z k) encTask encBits := by
  have g : ComputableTidilyInPolyTime (fun x : Task => x.2) encTask Variable.encTask := by fun_prop
  exact (Depth.View.scan h (Depth.master h)).link_pt ((Depth.EndKey.required_pt p).comp g)
    (id'.comp (by fun_prop)) ((selection_pt h z k).comp g)

theorem generate_pt : ComputableTidilyInPolyTime (generate h z k) encTask encBits := by
  have x : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.1) encTask encBool := by fun_prop
  have y : ComputableTidilyInPolyTime (fun x : Task => x.2.2.2.2.1.2) encTask encBool := by fun_prop
  exact y.cond (x.cond ((Depth.Final.generate_pt h).comp (by fun_prop)) (key_pt h z k))
    ((Variable.generate_pt h ⟨0,0,0⟩ z).comp (by fun_prop))

theorem effective : Pipeline encTask (generate h z k) := pipeline (generate_pt h z k)
end Calibrated
end ExpLUTSaved.Uniform
