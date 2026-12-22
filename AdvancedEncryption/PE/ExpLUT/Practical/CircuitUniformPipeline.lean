import PE.ExpLUT.Practical.CircuitUniformDepthInstances

/-! Closed polynomial bounds for the generator and the programs it emits.
The same transition function and two polynomial degrees work for every
input family. Neither a gate count nor a budget for the generated program
is required as a hypothesis. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM

def Pipeline {A : Type} (E : A ↪ List Bool) (F : A → List Bool) : Prop :=
  ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (c e u v : ℕ),
    let M := fun n => Machine.ofTM tm (c*(n+1)^e)
    (∀ n, (M n).Deterministic) ∧
    (∀ n, (M n).descLen = (M 0).descLen) ∧
    PolyCost (fun n => (M n).cost) e ∧
    (∀ x n, (E x).length ≤ n → (M n).run (E x) = PMF.pure (F x)) ∧
    (∀ x, (F x).length ≤ u*((E x).length + 1)^v) ∧
    ∀ (X : ℕ → A) (d : ℕ), PolyCost (fun i => (E (X i)).length) d →
      PolyCost (fun i => (M (E (X i)).length).cost) (d*e) ∧
      Assembler.Budget (fun i => F (X i)) (d*v)

theorem pipeline {A : Type} {E : A ↪ List Bool} {F : A → List Bool}
    (h : ComputableTidilyInPolyTime F E encBits) : Pipeline E F := by
  obtain ⟨k,S,hS,tm,c,e,det,desc,cost,run⟩ := Batch.timed h
  obtain ⟨u,v,p⟩ := h.polyBounded_length.exists_le
  refine ⟨k,S,hS,tm,c,e,u,v,det,desc,cost,run,p,?_⟩
  intro X d l
  have a := (l.add (PolyCost.const 1)).weaken (b := d) (by simp)
  obtain ⟨b,q⟩ := cost
  constructor
  · exact (((PolyCost.const b).mul (a.pow e)).weaken (by simp)).mono (fun i => q _)
  · apply Assembler.poly
    exact (((PolyCost.const u).mul (a.pow v)).weaken (by simp)).mono (fun i => p (X i))

namespace Depth
open Batch FinitePE BlockSampler
open Variable (Header)
open Param (Rotation)
variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)

theorem effective : Pipeline encTask (generate h a z) := pipeline (generate_pt h a z)

theorem growth {t : ℕ → ℕ} (s : ℕ → Header J) (x : ℕ → Query) {d : ℕ}
    (ht : PolyCost t d) (hr : PolyCost (fun i => (x i).2.2) d) :
    PolyCost (fun i => (encTask (input (t i) (s i) (x i))).length) d := by
  have u := PolyCost.const (2*Rotation.count J + 2*(70*64) + 2*(70*64))
  have b := (((PolyCost.const 2).mul ht).add (PolyCost.const 1)).add
    ((u.add hr).add (PolyCost.const 21))
  exact (b.weaken (by simp)).mono (fun i => (input_length (t := t i) (s i) (x i)).le)

theorem family {t : ℕ → ℕ} (H : ∀ i, FinitePE.Fits (atDepth p (t i)))
    (s : ℕ → Header J) (x : ℕ → Query) {d : ℕ}
    (ht : PolyCost t d) (hr : PolyCost (fun i => (x i).2.2) d) :
    let I := fun i => input (t i) (s i) (x i)
    let B := fun i => generate h a z (I i)
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (c e v : ℕ),
      let M := fun i => Machine.ofTM tm (c*((encTask (I i)).length+1)^e)
      PolyCost (fun i => (M i).cost) (d*e) ∧ Assembler.Budget B (d*v) ∧
      ∀ i, (M i).Deterministic ∧ (M i).descLen = (M 0).descLen ∧
        (M i).run (encTask (I i)) = PMF.pure (B i) ∧
        Assembler.Implements (B i) (target (H i) a (s i) (x i)) := by
  obtain ⟨k,S,hS,tm,c,e,u,v,det,_,_,run,_,b⟩ := effective h a z
  obtain ⟨cost,r⟩ := b _ d (growth s x ht hr)
  exact ⟨k,S,hS,tm,c,e,v,cost,r,fun i => ⟨det _,rfl,run _ _ le_rfl,
    implements h a z (H i) (s i) (x i)⟩⟩

end Depth
end ExpLUTSaved.Uniform
