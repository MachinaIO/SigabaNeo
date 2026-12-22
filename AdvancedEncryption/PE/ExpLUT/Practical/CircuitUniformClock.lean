import PE.ExpLUT.Practical.CircuitUniformPolyTime

/-! A single finite transition system for all books and retry counts.
Only the clock varies with the bound on the input length. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.KeyNet (InputData)
open ExpLUTSaved.KeyNet (input)

open Turing.MultiTapeTM

def Timed {A : Type} (E : A ↪ List Bool) (F : A → List Bool) : Prop :=
  ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (c d : ℕ),
    let run := fun n => Machine.ofTM tm (c*(n+1)^d)
    (∀ n, (run n).Deterministic) ∧
    (∀ n, (run n).descLen = (run 0).descLen) ∧
    PolyCost (fun n => (run n).cost) d ∧
    ∀ x n, (E x).length ≤ n → (run n).run (E x) = PMF.pure (F x)

theorem timed {A : Type} {E : A ↪ List Bool} {F : A → List Bool}
    (h : ComputableTidilyInPolyTime F E encBits) : Timed E F := by
  obtain ⟨t,s,ht,_,hc⟩ := h.computableInPolyTime
  obtain ⟨k,S,hS,tm,hm⟩ := Machine.exists_of_computable hc
  obtain ⟨c,d,l⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨k,S,hS,tm,c,d,fun _ => Machine.deterministic_ofTM _ _,fun _ => rfl,?_,?_⟩
  · have a : PolyCost (fun n => c*(n+1)^d) d := ⟨c,fun _ => le_rfl⟩
    exact (a.add (PolyCost.const (Machine.ofTM tm 0).descLen)).weaken (by simp)
  · intro x n e
    exact hm _ x ((l _).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right e 1) _)))

theorem universal : Timed Macro.encCall (fun x : Macro.Book × ℕ => Macro.gen x.1 x.2) :=
  timed Macro.gen_pt

end ExpLUTSaved.Uniform.Batch
