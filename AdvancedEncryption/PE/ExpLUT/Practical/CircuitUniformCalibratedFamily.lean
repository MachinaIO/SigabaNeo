import PE.ExpLUT.Practical.CircuitUniformCalibratedReplay
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Calibrated
open Batch FinitePE BlockSampler
open Depth (atDepth)
open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
open Param (once_pt both_pt)
variable {p : Params} {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ) {t : ℕ}

variable {k : ℕ}
theorem growth {t : ℕ → ℕ} (s : ℕ → Request J k) (x : ℕ → Query) {d : ℕ}
    (ht : PolyCost t d) (hr : PolyCost (fun i => (x i).2.2) d) :
    PolyCost (fun i => (encTask (input (t i) (s i) (x i))).length) d := by
  have u := PolyCost.const (2*prefixSize J k + 2*(70*64) + 2*(70*64))
  have b := (((PolyCost.const 2).mul ht).add (PolyCost.const 1)).add
    ((u.add hr).add (PolyCost.const 21))
  exact (b.weaken (by simp)).mono (fun i => (input_length (t := t i) (s i) (x i)).le)

theorem family {t : ℕ → ℕ} (H : ∀ i, FinitePE.Fits (atDepth p (t i)))
    (s : ℕ → Request J k) (x : ℕ → Query) {d : ℕ}
    (ht : PolyCost t d) (hr : PolyCost (fun i => (x i).2.2) d) :
    let I := fun i => input (t i) (s i) (x i)
    let B := fun i => generate h z k (I i)
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (c e v : ℕ),
      let M := fun i => Machine.ofTM tm (c*((encTask (I i)).length+1)^e)
      PolyCost (fun i => (M i).cost) (d*e) ∧ Assembler.Budget B (d*v) ∧
      ∀ i, (M i).Deterministic ∧ (M i).descLen = (M 0).descLen ∧
        (M i).run (encTask (I i)) = PMF.pure (B i) ∧
        Assembler.Implements (B i) (target (H i) (s i) (x i)) := by
  obtain ⟨k,S,hS,tm,c,e,u,v,det,_,_,run,_,b⟩ := effective h z k
  obtain ⟨cost,r⟩ := b _ d (growth s x ht hr)
  exact ⟨k,S,hS,tm,c,e,v,cost,r,fun i => ⟨det _,rfl,run _ _ le_rfl,
    implements h z (H i) (s i) (x i)⟩⟩

end Calibrated
end ExpLUTSaved.Uniform
