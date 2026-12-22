import PE.ExpLUT.Practical.CircuitUniformDraft

/-! The automatic transducer infers the required widths from the
rational input. Neither register allocation nor table entries are on
the request tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape.Auto
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
open PreimageSampling FixedPoint
open ExpLUTSaved.KeyNet (gpvWidth)
open ExpLUTSaved.CDT (U)
variable {A : Type} {E : A ↪ List Bool}
variable {p : Params} {n b d i j s : A → ℕ} {q : A → List ℕ}

open Portable (Shape encShape applyShape apply_pt shape)
open BlockSampler FinitePE
open ExpLUTSaved.Uniform.KeyNet (InputData)
open Virtual (Certified staged)
variable {J : InputData p} {f : Factors} (h : Fits p) (z : Initialized J.profile f)
  {k : ℕ} {tapes c e u v : ℕ} {S : Type} [Finite S] {tm : MultiTapeTM tapes Bool S}

abbrev Input := Draft × Work
abbrev encInput := encPair encDraft encWork
def registers (x : Input) := expand (layout x.1 x.2.2.1) x.2
def generate (x : Shape × Input) := applyShape x.1 (registers x.2)

theorem registers_pt : ComputableTidilyInPolyTime registers encInput Calibrated.encTask := by
  have a := fst encDraft encWork
  have y := snd encDraft encWork
  have q := y.snd'.fst'
  exact prod y.fst' (prod (render_pt (layout_pt a q) q) y.snd'.snd')

theorem generator_pt : ComputableTidilyInPolyTime generate (encPair encShape encInput) encBits :=
  apply_pt (fst _ _) (registers_pt.comp (snd _ _))

theorem portable : Pipeline (encPair encShape encInput) generate := pipeline generator_pt

abbrev Compiler (tm : MultiTapeTM tapes Bool S) (c e u v : ℕ) :=
  Certified tm c e u v encShape encInput generate

theorem controller :
    ∃ (tapes : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM tapes Bool S)
      (c e u v : ℕ), Compiler tm c e u v :=
  Virtual.specialize portable

structure Sized (x : Job J k) : Prop where
  data : J.data.bits = x.d.r.source.data.bits
  step : k = max x.d.spec.a.step.size x.d.spec.a.cutoff.size

def request (x : Job J k) : Input := (draft p J.data.seedCut,x.args)
def publicWord (x : Job J k) := encInput (request x)
def program (x : Job J k) := generate (shape h z k,request x)

theorem equation (x : Job J k) (a : Sized x) :
    program h z x = x.image h z := by
  have l : layout (draft p J.data.seedCut) (constants x.gadget x.rounding x.turns x.d.spec.a) =
      describe p J.data.bits k := by
    rw [layout_eq h,←x.agree,←a.data,←a.step]
  simp only [program,generate,registers,request,Job.args,input,l]
  exact Portable.shape_eq _ _ _ _

theorem result (w : Compiler tm c e u v) (x : Job J k) (a : Sized x) :
    Tables.Result (staged tm c e (Portable.direct h z k)) (publicWord x) (program h z x)
      (x.target h) := by
  have r : Assembler.Implements (program h z x) (x.target h) := by
    rw [equation h z x a]
    exact x.correct h z
  exact ⟨fun _ => Machine.deterministic_ofTM _ _,w.exact_run _ _,r,r.law⟩

end RationalTape.Auto
end ExpLUTSaved.Uniform
