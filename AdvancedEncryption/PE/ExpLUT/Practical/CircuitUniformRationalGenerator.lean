import PE.ExpLUT.Practical.CircuitUniformRender
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.RationalTape
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables Binary
open Calibrated (Request Setting realPins scalePins choiceCount matrix spread)
open PreimageSampling FixedPoint
open Param (bits Rotation)
variable {A : Type} {E : A ↪ List Bool}

open Batch (Query encQuery)
open FinitePE BlockSampler
variable {p : Params} {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ) {t : ℕ}

abbrev Work := ℕ × Choices × Binary.Payload
abbrev encWork := encPair encUnary (encPair encChoices Binary.encPayload)

def expand (u : Layout) (x : Work) : Calibrated.Task :=
  (x.1,render u x.2.1,x.2.2)

theorem expand_pt (u : Layout) :
    ComputableTidilyInPolyTime (expand u) encWork Calibrated.encTask :=
  prod (fst _ _) (prod (render_pt (const _) (by fun_prop)) (by fun_prop))

def generate := Calibrated.generate h z k ∘ expand (describe p J.data.bits k)
theorem generate_pt : ComputableTidilyInPolyTime (generate h z k) encWork encBits :=
  (Calibrated.generate_pt h z k).comp (expand_pt _)
theorem effective : Pipeline encWork (generate h z k) := pipeline (generate_pt h z k)

variable {k : ℕ} {g r : ℚ} {i m : ℕ}
def input (g r : ℚ) (i t : ℕ) (d : Request J k) (x : Query) : Work :=
  (t,constants g r i d.spec.a,bits Variable.bankPins d.r.bank,bits Variable.bankPins d.g,x)

theorem render_eq (d : Request J k) (e : d.r.source.data = Tables.data p i g r m) :
    render (describe p J.data.bits k) (constants g r i d.spec.a) = Calibrated.prefixBits d := by
  have a : d.r.rotation.point = roots p i := by
    change d.r.source.data.roots = _
    rw [e]; rfl
  have v : d.r.pack.data = Tables.data p i g r m := by rw [Setting.pack_eq,e]
  have u : d.r.round.sigma = (q64 (pair r)).toNat := by
    rw [Setting.round,v,sigma_eq]; rfl
  have l (x) : (d.r.digit x).sigma = Tables.digit p g x := by
    rw [Setting.digit,v]; rfl
  simp only [render,describe,constants,Calibrated.prefixBits,registers_eq,build_eq _ a,
    cov_eq p J.data.bits i m g r,←u,record_eq,grid_eq J.data.bits g _ l,v,List.append_assoc]

theorem expand_eq (d : Request J k) (e : d.r.source.data = Tables.data p i g r m)
    (x : Query) : expand (describe p J.data.bits k) (input g r i t d x) =
      Calibrated.input t d x := by
  simp only [expand,input,render_eq d e,Calibrated.input]

theorem implements (H : FinitePE.Fits (Depth.atDepth p t)) (d : Request J k)
    (e : d.r.source.data = Tables.data p i g r m) (x : Query) :
    Assembler.Implements (generate h z k (input g r i t d x)) (Calibrated.target H d x) := by
  rw [generate,Function.comp_apply,expand_eq d e]
  exact Calibrated.implements h z H d x

end ExpLUTSaved.Uniform.RationalTape
