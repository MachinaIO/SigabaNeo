import PE.ExpLUT.Practical.CircuitUniformRationalGenerator

/-! One finite generator for all rational inputs, stages, positive
program depths and schedules within a given arithmetic architecture.
Only the rational numerators/denominators and the raw divisor need binary
length bounds in addition to the three unary counts. -/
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

structure Job (J : KeyNet.InputData p) (k : ℕ) where
  d : Request J k
  gadget : ℚ
  rounding : ℚ
  turns : ℕ
  depth : ℕ
  pos : 0 < depth
  agree : d.r.source.data = Tables.data p turns gadget rounding J.data.seedCut
  query : Query

namespace Job
variable {k : ℕ}

def args (x : Job J k) : Work := input x.gadget x.rounding x.turns x.depth x.d x.query
def publicTape (x : Job J k) := encWork x.args
def image (x : Job J k) := generate h z k x.args

noncomputable def target (x : Job J k) : Stage :=
  Calibrated.target (Depth.resize h x.pos) x.d x.query

theorem correct (x : Job J k) : Assembler.Implements (x.image h z) (x.target h) :=
  implements h z (Depth.resize h x.pos) x.d x.agree x.query

def ratioBits (x : ℚ) := 2*(x.num.natAbs.size+1)+1+x.den.size
def payloadSize (x : Job J k) :=
  let a := x.d.spec.a
  2*x.depth+1+(2*(2*(2*ratioBits x.gadget+1+ratioBits x.rounding)+1+
    (2*x.turns+1+(2*a.raw.size+1+(2*a.step.size+1+a.cutoff.size))))+1+
    (2*(70*64)+2*(70*64)+x.query.2.2+20))

theorem length_eq (x : Job J k) : x.publicTape.length = x.payloadSize := by
  simp only [publicTape,args,input,encWork,encChoices,constants,encRatio,pair,encTriple,triple,
    encPayload,encQuery,Batch.encMode,length_encPair,encBits_apply,Param.bits,List.length_ofFn,
    encUnary_apply,List.length_replicate,encBool_apply,List.length_singleton,length_encIntBin,
    encNat_apply,Nat.size_eq_bits_len,payloadSize,ratioBits]
  omega

structure Growth (X : ℕ → Job J k) (d : ℕ) : Prop where
  turns : PolyCost (fun i => (X i).turns) d
  depth : PolyCost (fun i => (X i).depth) d
  raw : PolyCost (fun i => (X i).d.spec.a.raw.size) d
  count : PolyCost (fun i => (X i).query.2.2) d
  gadget : PolyCost (fun i => ratioBits (X i).gadget) d
  rounding : PolyCost (fun i => ratioBits (X i).rounding) d

theorem size {X : ℕ → Job J k} {d : ℕ} (v : Growth X d) :
    PolyCost (fun i => (X i).publicTape.length) d := by
  have c := PolyCost.const (Adjustable.len k+70*64+40)
  have b := (PolyCost.const 8).mul
    ((((((v.turns.add v.depth).add v.raw).add v.count).add v.gadget).add v.rounding).add c)
  apply (b.weaken (b := d) (by simp)).mono
  intro i
  have a := Nat.size_le.mpr (X i).d.spec.step
  have j := Nat.size_le.mpr (X i).d.spec.limit
  rw [length_eq,payloadSize]
  omega

theorem machine :
    ∃ (tapes : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM tapes Bool S) (c e v : ℕ),
      let M := fun n => Machine.ofTM tm (c*(n+1)^e)
      (∀ n, (M n).Deterministic) ∧ (∀ n, (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      (∀ (x : Job J k) (n : ℕ), x.publicTape.length ≤ n →
        (M n).run x.publicTape = PMF.pure (x.image h z) ∧
        Assembler.Implements (x.image h z) (x.target h)) ∧
      ∀ X : ℕ → Job J k, ∀ d, Growth X d →
        PolyCost (fun i => (M (X i).publicTape.length).cost) (d*e) ∧
        Assembler.Budget (fun i => (X i).image h z) (d*v) := by
  obtain ⟨tapes,S,hS,tm,c,e,u,v,det,desc,cost,run,_,b⟩ := effective h z k
  exact ⟨tapes,S,hS,tm,c,e,v,det,desc,cost,fun x n l => ⟨run x.args n l,x.correct h z⟩,
    fun X d g => b (fun i => (X i).args) d (size g)⟩

end Job
end ExpLUTSaved.Uniform.RationalTape
