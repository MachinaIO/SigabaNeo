import PE.ExpLUT.ReductionOracleSelMidDetD

/-!
# The middle of `sel`: the deterministic part

After the samplers, the middle runs phase A, the attribute loop and the automorphism loop
(`det_run`), with the facts `PA`, `PCt … κ` and `PDt … b` between the meanings.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

variable {C : Consts}

theorem detBody_eq (C : Consts) : detBody C = nodesA C ++
    [.loop "t" (oc C "kk") (.seq (bodyCn C)), .loop "t" (oc C "b") (.seq (bodyDn C))] := rfl

/-- The facts of the deterministic part, from the meaning `σ` after the samplers to `σ'`. -/
structure DetFacts (D : Dims) (κ Sw : ℕ) (xb : ℕ → ℕ) (σ σ' : SB → ℕ → Rg D) : Prop where
  ex : ∃ σA σC, PA D κ σ σA ∧
    (∀ b, b ≠ .mpk2 → b ≠ .ct2 → b ≠ .x1 → b ≠ .hs0 → b ≠ .hs1 → b ≠ .hbz → σA b = σ b) ∧
    PCt D κ Sw xb κ σA σC ∧ PDt D κ D.b σC σ'

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- **The deterministic part of the middle.** -/
theorem det_run (env : String → ℕ) {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ) {xbl : List ℕ} (hxb : F "r.xb2" = xbl) (hlen : xbl.length = C.κ)
    (h256 : ∀ v ∈ xbl, v < 256) :
    ∃ F', Node.runAll (rcircuit C A kA a) kA HB (detBody C) env (Eg C F ++ s.prefixed ap) =
        pure (Eg C F' ++ s.prefixed ap) ∧
      ∃ σ', SRep C F' σ' ∧ DetFacts C.D C.κ C.S (fun t => xbl.getD t 0) σ σ' ∧
        ∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x := by
  rw [detBody_eq]
  refine phaseA A kA a s env hrep fun FA σA rA hA kA' uA => ?_
  refine phaseC A kA a s env rA (xbl := xbl) (by rw [uA _ xb2_ne, hxb]) hlen h256
    fun FC σC rC hC uC => ?_
  refine phaseD A kA a s env rC fun FD σD rD hD uD => ?_
  exact sx_nil ⟨σD, rD, ⟨σA, σC, hA, kA', hC, hD⟩, fun x hx => by rw [uD x hx, uC x hx, uA x hx]⟩

end AdvancedCryptography.ExpLUT.Red.Oracle

end
