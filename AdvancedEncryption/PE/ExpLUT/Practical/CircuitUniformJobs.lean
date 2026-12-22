import PE.ExpLUT.Practical.CircuitUniformRadius

/-! Compact jobs. The depth used to compute roots is independent of the
branching-program bound. The same finite machine serves all the jobs in
the theorem, including every stage and protocol at every retry count. -/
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

structure Job (J : KeyNet.InputData p) (k : ℕ) where
  turns : ℕ
  depth : ℕ
  pos : 0 < depth
  distribution : Adjustable.Spec k
  bank : Factors
  valid : Initialized J.profile bank
  noise : Factors
  query : Query

namespace Job
variable {k : ℕ}

def request (x : Job J k) : Request J k :=
  ⟨⟨rotation h J x.turns,x.bank,x.valid,x.noise⟩,x.distribution⟩

def args (x : Job J k) : Task :=
  (x.turns,x.depth,triple x.distribution.a,bits bankPins x.bank,bits bankPins x.noise,x.query)

def publicTape (x : Job J k) := encTask x.args
def image (x : Job J k) := generate h z k x.args

noncomputable def target (x : Job J k) : Stage :=
  Depth.target (Depth.resize h x.pos) x.distribution.a (x.request h).toHeader x.query

theorem correct (x : Job J k) : Assembler.Implements (x.image h z) (x.target h) :=
  implements h z (Depth.resize h x.pos) (x.request h) (i := x.turns) rfl x.query

theorem length_eq (x : Job J k) :
    x.publicTape.length = length x.distribution.a x.turns x.depth x.query.2.2 := by
  simp only [publicTape,args,encTask,encTriple,triple,encPayload,encQuery,Batch.encMode,length_encPair,
    encBits_apply,bits,List.length_ofFn,encUnary_apply,List.length_replicate,encBool_apply,
    List.length_singleton,encNat_apply,Nat.size_eq_bits_len,length]
  omega

structure Growth (X : ℕ → Job J k) (d : ℕ) : Prop where
  turns : PolyCost (fun i => (X i).turns) d
  depth : PolyCost (fun i => (X i).depth) d
  raw : PolyCost (fun i => (X i).distribution.a.raw.size) d
  count : PolyCost (fun i => (X i).query.2.2) d

theorem size {X : ℕ → Job J k} {d : ℕ} (v : Growth X d) :
    PolyCost (fun i => (X i).publicTape.length) d := by
  have two := PolyCost.const 2
  have c := PolyCost.const (2*Adjustable.len k+Adjustable.len k+2*(70*64)+2*(70*64)+40)
  have b := ((two.mul v.turns).add (two.mul v.depth)).add
    (((two.mul (two.mul v.raw)).add v.count).add (two.mul c))
  apply (b.weaken (b := d) (by simp)).mono
  intro i
  have a := Nat.size_le.mpr (X i).distribution.step
  have j := Nat.size_le.mpr (X i).distribution.limit
  rw [length_eq,length]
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
end ExpLUTSaved.Uniform.Binary
