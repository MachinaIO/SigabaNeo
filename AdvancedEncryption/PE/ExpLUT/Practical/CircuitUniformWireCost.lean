import PE.ExpLUT.Practical.CircuitUniformWireMachine

/-! The complete finite control and the output machine are charged.
No existence witness, oracle or table search is used by the generator. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

open Portable (shape)
open Batch (Query)
open Calibrated (Request input prefixSize)
open BlockSampler FinitePE
variable {p : Params} {J : KeyNet.InputData p} {f : Factors} (h : Fits p)
  (b : Initialized J.profile f) {t : ℕ}

local notation "cn" => PolyCost.const
variable {P : ℕ → Params} (H : ∀ i, Fits (P i)) {g : ℕ}
  {I : ∀ i, KeyNet.InputData (P i)} {F : ℕ → Factors} (Z : ∀ i, Initialized (I i).profile (F i))
  {L : ℕ → ℕ} {X : ∀ i, RationalTape.Job (I i) (L i)}
  {B : ℕ → List Bool} {N : ℕ → ℕ} {R : ℕ → Render} {d v : ℕ}

theorem charges (W : ∀ i, Wired (N i) (R i)) (w : PolyCost N g)
    (a : ℕ → List Bool) (e : ∀ i, (a i).length = N i)
    (l : PolyCost (fun i => (R i (a i)).length) v) :
    Virtual.Charges (fun i => (W i).machine) (v+g) 1 := by
  have t : PolyCost (fun i => (W i).machine.time) (v+g) :=
    (l.mul ((((cn 2).mul w).add (cn 1)).weaken (by simp))).mono fun i => (W i).time (e i)
  have s : PolyCost (fun i => (W i).machine.states) (v+g) :=
    ((t.add (cn 1)).weaken (by simp)).mono fun i => (W i).states.le
  have b := ((cn 6).mul s).mul ((cn 4).add s)
  have p : PolyCost (fun i => (W i).machine.descLen) (2*(v+g)) := by
    apply (b.weaken (by simp; omega)).mono
    intro i
    rw [Wired.description]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.size_le_self _) _)
  exact ⟨fun i => (W i).deterministic,s,p,t.weaken (by simp),(t.add p).weaken (by simp)⟩

open RationalTape.Auto (Growth Sized program input_size field_size width_size costs)
theorem family (b : Growth P I L X g) (a : ∀ i, Sized (X i)) :
    let M := fun i => build (H i) (Z i) (L i) (X i).depth (X i).query
    let T := fun i => pins (X i).d (X i).query
    let A := fun i => program (H i) (Z i) (X i)
    PolyCost (fun i => (T i).length) g ∧
    (∃ v, Virtual.Charges M (6*g*v+g) 1 ∧ Assembler.Budget A (6*g*v)) ∧
    ∀ i, Tables.Result (fun _ => M i) (T i) (A i) ((X i).target (H i)) := by
  let N := fun i => count (I i) (L i) (X i).query
  let T := fun i => pins (X i).d (X i).query
  let S := fun i => shape (H i) (Z i) (L i)
  let W := fun i => compiler (S i) (X i).query (X i).depth (N i)
  have eq : ∀ i, (T i).length = N i := fun i => pin_length _ _
  have l := input_size H b
  have p := Portable.Size.prefix_fee H (field_size a l) (width_size H a l)
  have n : PolyCost N g := by
    apply ((p.add (cn (70*64+70*64))).weaken (by simp)).mono
    intro i
    unfold N count
    split_ifs <;> omega
  refine ⟨n.mono fun i => (eq i).le,?_,fun i => exact (H i) (Z i) (X i) (a i)⟩
  obtain ⟨k,U,fin,c,j,u,v,e,w⟩ := RationalTape.Auto.controller
  obtain ⟨_,_,budget,_⟩ := costs H Z a w b
  refine ⟨e,charges W n T eq (budget.bits.mono ?_),budget⟩
  intro i
  have y := agreement (S i) (input (X i).depth (X i).d (X i).query)
  rw [pin_eq,Portable.shape_eq] at y
  rw [output_eq _ _ _ (a i)]
  exact (congrArg List.length y).le

end Wiring
end ExpLUTSaved.Uniform
