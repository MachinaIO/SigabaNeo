import PE.ExpLUT.Practical.CircuitUniformRawSize

/-! End-to-end theorem with one transition rule. The input contains
a reusable architecture. The lengths of its actual serialized gates
and addresses were bounded separately in ShapeSize. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open FinitePE
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.KeyNet.Bounds
open Moving
variable {P : ℕ → Params} (H : ∀ i, FinitePE.Fits (P i))
  {K D : ℕ → ℕ} (k : PolyCost K d) (w : PolyCost D d)

open Calibrated (anchorCharge retryCharge classicCharge probeCharge testBudget)
open Depth.EndKey (input work)
open BlockSampler
variable {J : ∀ i, InputData (P i)} {f : ℕ → Factors} (z : ∀ i, Initialized (J i).profile (f i))
    {L : ℕ → ℕ} (l : PolyCost L d) (j : PolyCost (fun i => (J i).data.bits) d)

open Calibrated (key basic indexed retried pickTest rowTest keyPlan Request prefixSize choiceCount spread)
open Depth.EndKey (run retryRun)
open Adjustable (totalCost)
open Param (Rotation)

open RationalTape (Job describe encLayout encWork)
open RationalTape.Job (ratioBits)
variable (trap : PolyCost (fun i => scale (P i).sigmaT) d)
  (err : PolyCost (fun i => scale (P i).sigmaChi) d)
  {X : ∀ i, Job (J i) (L i)}

structure Growth (P : ℕ → Params) (J : ∀ i, InputData (P i)) (L : ℕ → ℕ)
    (X : ∀ i, Job (J i) (L i)) (d : ℕ) : Prop where
  limit : PolyCost L d
  precision : PolyCost (fun i => (J i).data.bits) d
  trap : PolyCost (fun i => scale (P i).sigmaT) d
  err : PolyCost (fun i => scale (P i).sigmaChi) d
  sigma : PolyCost (fun i => ratioBits (P i).sigma) d
  turns : PolyCost (fun i => (X i).turns) d
  depth : PolyCost (fun i => (X i).depth) d
  rawBits : PolyCost (fun i => (X i).d.spec.a.raw.size) d
  count : PolyCost (fun i => (X i).query.2.2) d
  gadget : PolyCost (fun i => ratioBits (X i).gadget) d
  rounding : PolyCost (fun i => ratioBits (X i).rounding) d

def args (X : ∀ i, Job (J i) (L i)) (i : ℕ) :=
  raw (H i) (z i) (X i).depth (X i).d (X i).gadget (X i).rounding (X i).turns (X i).query

include H z in
theorem size (g : Growth P J L X d) : Short encRaw (args H z X) (6*d) :=
  raw_length H z g.limit g.precision g.trap g.err (X := X) g.sigma g.turns g.depth g.rawBits
    g.count g.gadget g.rounding

theorem end_to_end :
    ∃ (tapes : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM tapes Bool S) (c e u v : ℕ),
      let M := fun n => Machine.ofTM tm (c*(n+1)^e)
      (∀ n, (M n).Deterministic ∧ (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      ∀ (P : ℕ → Params) (H : ∀ i, FinitePE.Fits (P i))
        (J : ∀ i, InputData (P i)) (f : ℕ → Factors) (z : ∀ i, Initialized (J i).profile (f i))
        (L : ℕ → ℕ) (X : ∀ i, Job (J i) (L i)) (d : ℕ), Growth P J L X d →
        let W := args H z X
        let B := fun i => generate (W i)
        let N := fun i => (encRaw (W i)).length
        PolyCost N (6*d) ∧ PolyCost (fun i => (M (N i)).cost) (6*d*e) ∧
        Assembler.Budget B (6*d*v) ∧
        ∀ i, (B i).length ≤ u*(N i+1)^v ∧
          (∀ n, N i ≤ n → (M n).run (encRaw (W i)) = PMF.pure (B i)) ∧
          Assembler.Implements (B i) ((X i).target (H i)) ∧
          ∀ y, let A := Assembler.compile (B i)
               let T := (X i).target (H i)
               A.run y = T.law y ∧ ∀ w : List Bool, w.length = A.time →
                 FiniteTM.replay A y w = pure (true,T.eval y (w.take T.coinCount)) := by
  obtain ⟨tapes,S,hS,tm,c,e,u,v,det,desc,cost,run,bound,b⟩ := machine
  refine ⟨tapes,S,hS,tm,c,e,u,v,fun i => ⟨det i,desc i⟩,cost,?_⟩
  intro P H J f z L X d g
  have q := size H z g
  obtain ⟨m,a⟩ := b _ (6*d) q
  refine ⟨q,m,a,fun i => ⟨bound _,run _,?_⟩⟩
  have x := raw_ok (H i) (z i) (Depth.resize (H i) (X i).pos) (X i).d (X i).agree (X i).query
  exact ⟨x,x.law⟩

end Size
end ExpLUTSaved.Uniform.Portable
