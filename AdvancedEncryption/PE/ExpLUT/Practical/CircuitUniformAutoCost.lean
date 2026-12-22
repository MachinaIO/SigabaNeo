import PE.ExpLUT.Practical.CircuitUniformRequestSize

/-! Polynomial descriptions, clocks, and execution costs from raw
public lengths. The arithmetic architecture and the request are both
charged. No precomputed bit-size bounds are arguments. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape.Auto
open Turing.MultiTapeTM
open Portable (Shape encShape applyShape apply_pt shape)
open Portable.Size (Short bounded scale shape_size)
open BlockSampler FinitePE
open ExpLUTSaved.Uniform.KeyNet (InputData)
open Virtual (Certified staged)
open Job (ratioBits)
local notation "cn" => PolyCost.const
variable {P : ℕ → Params} (H : ∀ i, Fits (P i)) {d : ℕ}
  {J : ∀ i, InputData (P i)} {f : ℕ → Factors} (z : ∀ i, Initialized (J i).profile (f i))
  {L : ℕ → ℕ} {X : ∀ i, Job (J i) (L i)}
  (a : ∀ i, Sized (X i)) (s : PolyCost (fun i => (publicWord (X i)).length) d)

theorem scale_size {r : ℕ → ℚ} (w : PolyCost (fun i => ratioBits (r i)) d) :
    PolyCost (fun i => scale (r i)) d :=
  ((w.add (cn 65)).weaken (by simp)).mono fun i =>
    (noise_bits ⟨r i,FinitePE.factors,none⟩).trans (raw_bits _)

include H a z
theorem paid_size (g : Growth P J L X d) :
    Short (encPair encShape encInput)
      (fun i => (shape (H i) (z i) (L i),request (X i))) (6*d) := by
  have m := input_size H g
  have l := field_size a m
  have w := width_size H a m
  have t : Short encInput (fun i => request (X i)) d := m
  exact Portable.Size.pair (shape_size H z l w (scale_size g.trap) (scale_size g.err))
    (t.raise (by omega))

theorem board_size (g : Growth P J L X d) :
    PolyCost (fun i => (Portable.direct (H i) (z i) (L i)).length) (6*d) := by
  apply PolyCost.mono (paid_size H z a g)
  intro i
  rw [encPair_apply,List.length_append]
  exact Nat.le_add_right _ _

variable {tapes c e u v : ℕ} {S : Type} [Finite S] {tm : MultiTapeTM tapes Bool S}
theorem costs (w : Compiler tm c e u v) (g : Growth P J L X d) :
    let M := fun i => staged tm c e (Portable.direct (H i) (z i) (L i))
    let N := fun i => (publicWord (X i)).length
    let B := fun i => program (H i) (z i) (X i)
    PolyCost N d ∧ Virtual.Charges (fun i => M i (N i)) (6*d) e ∧
    Assembler.Budget B (6*d*v) ∧
    ∀ i, Tables.Result (M i) (publicWord (X i)) (B i) ((X i).target (H i)) := by
  have m := w.family (X := fun i => (shape (H i) (z i) (L i),request (X i)))
    (paid_size H z a g)
  exact ⟨input_size H g,m.1,m.2,fun i => result (H i) (z i) w _ (a i)⟩

omit H z a in
theorem uniform :
    ∃ (tapes : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM tapes Bool S)
      (c e u v : ℕ), Compiler tm c e u v ∧
    ∀ (P : ℕ → Params) (H : ∀ i, Fits (P i)) (J : ∀ i, InputData (P i)) (f : ℕ → Factors)
      (z : ∀ i, Initialized (J i).profile (f i)) (L : ℕ → ℕ) (X : ∀ i, Job (J i) (L i))
      (_ : ∀ i, Sized (X i)) (d : ℕ), Growth P J L X d →
    let M := fun i => staged tm c e (Portable.direct (H i) (z i) (L i))
    let N := fun i => (publicWord (X i)).length
    let B := fun i => program (H i) (z i) (X i)
    PolyCost N d ∧ Virtual.Charges (fun i => M i (N i)) (6*d) e ∧
    Assembler.Budget B (6*d*v) ∧
    ∀ i, Tables.Result (M i) (publicWord (X i)) (B i) ((X i).target (H i)) := by
  obtain ⟨tapes,S,hS,tm,c,e,u,v,w⟩ := controller
  exact ⟨tapes,S,hS,tm,c,e,u,v,w,fun _ H _ _ z _ _ b _ g => costs H z b w g⟩

end RationalTape.Auto
end ExpLUTSaved.Uniform
