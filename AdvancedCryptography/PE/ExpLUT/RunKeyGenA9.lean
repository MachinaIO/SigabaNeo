import PE.ExpLUT.RunKeyGenA8

noncomputable section

/-!
# Part A of `keyGen`: one step of the evaluation

The loop of the table (`lut_run`) and one step `i` of the evaluation: `Acur` goes from
`evalPKAt i` to `evalPKAt (i + 1)` (`step_run`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

theorem matF_zero {D : Dims} {q : ℕ} (hq : q < 4 * D.K) :
    (0 : ℕ → Rg D) q = matF D (0 : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) q := by
  obtain ⟨a, x, rfl⟩ := exists_entry hq
  rw [matF_idx]
  rfl

/-- The loop of the table. -/
def lutN : Node := .loop "j" "W" lutBody

/-- The body of the loop of the evaluation. -/
def stepBody : Node := .seq [
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
  .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAin" (.mul "i" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := 0, terms := [] } }],
  .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }],
  roundsN,
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
  lutN]

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S : ℕ) {κ : ℕ} (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims} (mpk : MPKt D κ) (L : List ℕ)

include hc in
/-- **The loop of the table**: `Acur ← Σ_{j < W} A_j G⁻¹(α_j G)`. -/
theorem lut_run {env : String → ℕ} (he : EnvA D κ env) {s0 s : Store}
    (hsafe : Safe (explutCircuit S) κ lutN env) {α : ℕ → Rg D}
    (R : ℕ → Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (h0 : RoundsInv S mpk L env s0 α (2 ^ D.b) R s)
    (hA : HasR D.N D.K s "Acur" (4 * D.K) (matF D 0)) :
    Good NF (fun s' => Fits (explutCircuit S) κ env s' ∧ Base mpk L s' ∧ Fr s0 s' ∧
        (∃ g, HasR D.N D.K s' "Ar" (2 ^ D.b * (4 * D.K)) g) ∧
        (∃ g, HasR D.N D.K s' "aG" (4 * D.K) g) ∧
        HasR D.N D.K s' "Acur" (4 * D.K)
          (matF D (∑ j ∈ Finset.range (2 ^ D.b), smulPK (setting D) (α j) (R j))))
      (Node.run (explutCircuit S) κ H lutN env s) := by
  obtain ⟨hnj, hsafe'⟩ := hsafe
  have hl := good_loop (explutCircuit S) κ H NF (i := "j") (n := "W") (b := lutBody) (env := env) (s := s)
    (fun jj s' => RoundsInv S mpk L env s0 α (2 ^ D.b) R s' ∧
      HasR D.N D.K s' "Acur" (4 * D.K)
        (matF D (∑ j ∈ Finset.range jj, smulPK (setting D) (α j) (R j)))) ?_ ⟨h0, by rw [Finset.range_zero, Finset.sum_empty]; exact hA⟩
  · rw [show Size.eval κ env (Size.var "W") = 2 ^ D.b from he.W] at hl
    refine good_mono NF ?_ hl
    rintro s' ⟨⟨hs', hb', hfr', -, haG', g, hAr', -⟩, hA'⟩
    exact ⟨hs', hb', hfr', ⟨g, hAr'⟩, haG', hA'⟩
  · intro jj hjj s1 ⟨⟨hs1, hb1, hfr1, hcoef1, ⟨gaG, haG1⟩, g, hAr1, hg1⟩, hA1⟩
    rw [show Size.eval κ env (Size.var "W") = 2 ^ D.b from he.W] at hjj
    have he2 := envA_bind he (Or.inr (Or.inr rfl)) jj
    refine good_mono NF ?_ (lut_step S H NF hc mpk L he2 (bv_self _ _ _) hjj (hsafe' jj (by
        rw [show Size.eval κ env (Size.var "W") = 2 ^ D.b from he.W]; exact hjj))
      ((fits_bindVar _ κ jj hnj s1).mpr hs1) hb1 hfr1 hcoef1 hAr1 (R jj) (hg1 jj hjj) haG1 _ hA1)
    rintro s2 ⟨hs2, hb2, hfr2, hcoef2, hAr2, haG2, hA2⟩
    refine ⟨⟨(fits_bindVar _ κ jj hnj s2).mp hs2, hb2, hfr2, hcoef2, haG2, g, hAr2, hg1⟩, ?_⟩
    rw [Finset.sum_range_succ]
    exact hA2

end Run

end AdvancedCryptography.ExpLUT.Arch.KGA
