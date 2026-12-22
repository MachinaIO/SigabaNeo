import PE.ExpLUT.Practical.CircuitUniformSelectLink
/-! One transition system for the unary depth and schedule, two selectors,
spectral roots and multiplier banks, and the three scalar inputs of the
extension distribution. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 450000
set_option maxRecDepth 6000

namespace Adjustable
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

abbrev Task := List Bool × Depth.Task
abbrev encTask := encPair encBits Depth.encTask

def args (x : Task) := x.1 ++ Variable.concat x.2.2
def query (x : Task) := x.2.2.2.2.2
def needed (x : Task) := if (query x).1.1 then false else
  if (query x).1.2 then (query x).2.1.1 else false
def dispatch (x : Task) :=
  if (query x).2.1.2 then rCall h z k (args x) (query x).2.2 else iCall h z k (args x) (query x).2.2

def link (x : Task) := (Depth.View.scan h (Depth.master h)).link
  (Depth.EndKey.required p x.2.2) x.2.1 (dispatch h z k x)

def generate (x : Task) :=
  if needed x then link h z k x else Depth.generate h ⟨0,0,0⟩ z x.2

theorem needed_pt : ComputableTidilyInPolyTime needed encTask encBool := by
  have s : ComputableTidilyInPolyTime (fun x => (query x).1.1) encTask encBool := by unfold query; fun_prop
  have j : ComputableTidilyInPolyTime (fun x => (query x).1.2) encTask encBool := by unfold query; fun_prop
  have v : ComputableTidilyInPolyTime (fun x => (query x).2.1.1) encTask encBool := by unfold query; fun_prop
  exact s.cond (const _) (j.cond v (const _))

theorem dispatch_pt : ComputableTidilyInPolyTime (dispatch h z k) encTask encCall := by
  have e : ComputableTidilyInPolyTime (fun x => (query x).2.1.2) encTask encBool := by unfold query; fun_prop
  have j : ComputableTidilyInPolyTime (fun x => (query x).2.2) encTask encUnary := by unfold query; fun_prop
  have a : ComputableTidilyInPolyTime args encTask encBits :=
    bitsAppend (by fun_prop) (Variable.concat_pt.comp (by fun_prop))
  have q := e.cond ((retry_pt h z k).comp (prod a j)) ((index_pt h z k).comp (prod a j))
  simp only [Function.comp_def] at q
  exact q

theorem generate_pt : ComputableTidilyInPolyTime (generate h z k) encTask encBits := by
  have b : ComputableTidilyInPolyTime (fun x : Task => x.2.2) encTask Variable.encTask := by fun_prop
  have l : ComputableTidilyInPolyTime (link h z k) encTask encBits :=
    (Depth.View.scan h (Depth.master h)).link_pt ((Depth.EndKey.required_pt p).comp b)
      (id'.comp (by fun_prop)) (dispatch_pt h z k)
  have v : ComputableTidilyInPolyTime (fun x : Task => x.2) encTask Depth.encTask := by fun_prop
  have u := needed_pt.cond l ((Depth.generate_pt h ⟨0,0,0⟩ z).comp v)
  simp only [Function.comp_def] at u
  exact u

theorem effective : Pipeline encTask (generate h z k) := pipeline (generate_pt h z k)
end Adjustable
end ExpLUTSaved.Uniform
