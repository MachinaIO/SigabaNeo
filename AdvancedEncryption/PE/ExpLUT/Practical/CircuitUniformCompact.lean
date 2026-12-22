import PE.ExpLUT.Practical.CircuitUniformRegisters
/-! The compact public format omits the quadratic array of roots. Its
first two fields are the unary half-angle count and the unary program
depth. Three binary distribution parameters, two banks, selectors and
the unary retry count follow. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Binary
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
variable {A : Type} {E : A ↪ List Bool}

open Batch (Query encQuery)
open Adjustable (Request)
open Param (bits Rotation)
open Variable (bankPins)
open FinitePE BlockSampler
variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ) {t : ℕ}

abbrev Payload := List Bool × List Bool × Query
abbrev Task := ℕ × ℕ × Triple × Payload
abbrev encPayload := encPair encBits (encPair encBits encQuery)
abbrev encTask := encPair encUnary (encPair encUnary (encPair encTriple encPayload))

def expand (n b k : ℕ) (x : Task) : Adjustable.Task :=
  (registers k x.2.2.1,x.2.1,build n x.1 b,x.2.2.2)
def generate := Adjustable.generate h z k ∘ expand p.n J.data.bits k

theorem expand_pt (n b k : ℕ) :
    ComputableTidilyInPolyTime (expand n b k) encTask Adjustable.encTask :=
  prod ((registers_pt k).comp (by fun_prop)) (prod (by fun_prop)
    (prod (build_pt (const n) (fst _ _) (const b)) (by fun_prop)))

theorem effective : Pipeline encTask (generate h z k) :=
  pipeline ((Adjustable.generate_pt h z k).comp (expand_pt _ _ _))

variable {k : ℕ}
def input (i t : ℕ) (d : Request J k) (x : Query) : Task :=
  (i,t,triple d.spec.a,bits bankPins d.f,bits bankPins d.g,x)

theorem expand_eq (d : Request J k) {i : ℕ} (g : d.rot.point = roots p i) (x : Query) :
    expand p.n J.data.bits k (input i t d x) = Adjustable.input t d x := by
  simp only [expand,input,registers_eq,build_eq d.rot g,Adjustable.input,
    Depth.input,Variable.input]

def length (a : Extension.Profile) (i t r : ℕ) :=
  2*i+1+(2*t+1+(2*(2*a.raw.size+1+(2*a.step.size+1+a.cutoff.size))+1+
    (2*(70*64)+2*(70*64)+r+20)))

theorem input_length (d : Request J k) (x : Query) (i t : ℕ) :
    (encTask (input i t d x)).length = length d.spec.a i t x.2.2 := by
  simp only [input,encTask,encTriple,triple,encPayload,encQuery,Batch.encMode,length_encPair,
    encBits_apply,bits,List.length_ofFn,encUnary_apply,List.length_replicate,encBool_apply,
    List.length_singleton,encNat_apply,Nat.size_eq_bits_len,length]
  omega

theorem implements (H : FinitePE.Fits (Depth.atDepth p t)) (d : Request J k) {i : ℕ}
    (g : d.rot.point = roots p i) (x : Query) :
    Assembler.Implements (generate h z k (input i t d x))
      (Depth.target H d.spec.a d.toHeader x) := by
  rw [generate,Function.comp_apply,expand_eq d g]
  exact Adjustable.implements h z H d x

end ExpLUTSaved.Uniform.Binary
