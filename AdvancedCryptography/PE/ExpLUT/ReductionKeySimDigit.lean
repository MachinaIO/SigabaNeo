import PE.ExpLUT.ReductionKeySimWords

/-!
# Public digit multiplication for the input and automorphism steps
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


theorem runDigit {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}
    {src v : String} {dst : KB} {o : ℕ} {A : Mat C.D} {Ad : DMat C.D}
    (hi : ∀ k, (atBase C src v "AD").eval k env = o * C.D.N)
    (hsrc : o + AD C.D ≤ EncRun.P C.D C.κ) (hout : M4 C.D ≤ dst.len C.D C.κ)
    (hf : DigitAt C.D (σ .mpk) o Ad) (hg : GAt C.D (σ .VA) A) :
    Run C F₀ env (mulDigit C src v dst) σ
      (fun τ ↦ Frame σ τ [dst] ∧ MatAtK C.D (τ dst) 0 (mulPK (setting C.D) A Ad)) := by
  unfold mulDigit
  refine Step.then_run (stepMM (x := .mpk) (y := .VA) (dst := dst) (m := M4 C.D)
    (n := G4 C.D) (p := 1) (ox := o) (oy := 0) (oo := 0) (by intro; simIx)
    (by intro; simIx) (by intro; simIx) hi (by rw [m4G4]; exact hsrc)
    (by intro; simIx) (by rw [zero_add, one_mul]; exact le_rfl)
    (by intro; simIx) (by rw [zero_add, mul_one]; exact hout)) ?_
  refine ⟨Frame.refl.put (by simp), ?_⟩
  rw [write_eq]
  exact digit_product hf hg

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
