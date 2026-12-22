import PE.ExpLUT.Practical.CircuitUniformExpansion

/-! The generator receives the complete root table, stage, protocol
selector and retry schedule as data. The ring, sampler and extension
constants are fixed across a machine's inputs. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 270000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Turing Turing.MultiTapeTM ComputableTidilyInPolyTime Batch Batch.Macro
open FinitePE BlockSampler CoinLoader.Gates

abbrev Task := List Bool × Query
abbrev encTask := encPair encBits encQuery

variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : Initialized J.profile f) (g : Vector (Fin (2^64)) 70)

theorem static_pt : ComputableTidilyInPolyTime (static h z (fun i => g[i]))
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

def request (x : Task) : Call :=
  let m := x.2.1
  let s := x.2.2.1
  let r := x.2.2.2
  let w := if s.1 then FinitePE.factors else fun i => g[i]
  if m.1 then (if m.2 then single (Image.build (decFile h))
    else single (Image.build (encFile h w)))
  else if m.2 then
    (if s.1 then (if s.2 then rCall h a z x.1 r else iCall h a z x.1 r)
      else static h z (fun i => g[i]) x.1)
  else single (Image.build (setupFile h w))

private theorem mux (f : BlockSampler.Factors → Call) : ComputableTidilyInPolyTime
    (fun x : Task => f (if x.2.2.1.1 then FinitePE.factors else fun i => g[i]))
    encTask encCall := by
  have b : ComputableTidilyInPolyTime (fun x : Task => x.2.2.1.1) encTask encBool := by fun_prop
  simp only [apply_ite f]
  exact b.cond (const _) (const _)

theorem selection_pt : ComputableTidilyInPolyTime
    (fun x : Task => if x.2.2.1.1 then
        (if x.2.2.1.2 then rCall h a z x.1 x.2.2.2 else iCall h a z x.1 x.2.2.2)
      else static h z (fun i => g[i]) x.1) encTask encCall := by
  have e : ComputableTidilyInPolyTime (fun x : Task => x.2.2.1.1) encTask encBool := by fun_prop
  have l : ComputableTidilyInPolyTime (fun x : Task => x.2.2.1.2) encTask encBool := by fun_prop
  have t : ComputableTidilyInPolyTime (fun x : Task => (x.1,x.2.2.2))
      encTask (encPair encBits encUnary) := by fun_prop
  have u : ComputableTidilyInPolyTime (fun x : Task => x.1) encTask encBits := by fun_prop
  have p := e.cond (l.cond ((retry_pt h a z).comp t) ((index_pt h a z).comp t))
      ((static_pt h z g).comp u)
  simp only [Function.comp_def] at p
  exact p

theorem request_pt : ComputableTidilyInPolyTime (request h a z g) encTask encCall := by
  have b : ComputableTidilyInPolyTime (fun x : Task => x.2.1.1) encTask encBool := by fun_prop
  have d : ComputableTidilyInPolyTime (fun x : Task => x.2.1.2) encTask encBool := by fun_prop
  unfold request
  exact b.cond
    (d.cond (const (single (Image.build (decFile h))))
      (mux g (fun w => single (Image.build (encFile h w)))))
    (d.cond (selection_pt h a z g)
      (mux g (fun w => single (Image.build (setupFile h w)))))

def generate (x : Task) := codeword (request h a z g x)
theorem generate_pt : ComputableTidilyInPolyTime (generate h a z g) encTask encBits :=
  gen_pt.comp (request_pt h a z g)

theorem generator : Timed encTask (generate h a z g) := timed (generate_pt h a z g)

end ExpLUTSaved.Uniform.Param
