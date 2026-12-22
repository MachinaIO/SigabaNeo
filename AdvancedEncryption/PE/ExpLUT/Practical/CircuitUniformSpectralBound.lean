import PE.ExpLUT.Practical.CircuitUniformStepBudget

/-! The project spectral hypotheses suffice to avoid exceptional steps.
The criterion is needed on every trap admitted by the parser when this
is used for an all-input generator. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Precision
open FixedPoint ExpLUTSaved.KeyNet
open ExpLUTSaved.Net ExpLUTSaved.RingNet ExpLUTSaved.EncNet
open SpectralSampler PreimageSampling FinitePE BlockSampler
open scoped ComplexConjugate
variable {n m k h b s : ℕ} {p : Params} {P : Profile p} {f : BlockSampler.Factors}

theorem herm (M : LDL.Mat n) : LDL.Herm (LDL.mirror M) := by
  intro i j
  rcases lt_trichotomy i j with a|a|a
  · simp [LDL.mirror,a.ne,a.ne',a,a.not_gt]
  · subst j
    simp [LDL.mirror]
  · simp [LDL.mirror,a.ne,a.ne',a,a.not_gt]

theorem spectral {T : Fin k → LDL.Vec n} {b α s₁ γ : ℝ}
    (hα : 0 ≤ α) (hg : 0 < γ) (hs : LDL.SpectralBound T s₁)
    (hm : γ ≤ b - α*s₁^2) (hf : LDL.Ready n k 64 γ b α)
    (u : LDL.sizeLimit (γ/2) (b+γ/2) ≤ 2^h) :
    Within (h+65) (LDL.assemble 64 b α T) 0 := by
  have hn := LDL.assemble_near 64 b hα T
  have he : 0 ≤ LDL.inputError k 64 α := by unfold LDL.inputError LDL.ulp; positivity
  have hw : LDL.Window (LDL.assemble 64 b α T)
      (γ - n * LDL.inputError k 64 α) (b + n * LDL.inputError k 64 α) := by
    intro x
    have a := abs_le.mp (hn.form_bound he x)
    have w := LDL.covariance_window hα hs hm x
    constructor <;> linarith
  have g : 0 < γ/2 := by positivity
  have b' : 0 ≤ b+γ/2 := by nlinarith [mul_nonneg hα (sq_nonneg s₁)]
  unfold LDL.Ready at hf
  obtain ⟨_,hl,_⟩ := LDL.elimination 64 g b' (A := LDL.assemble 64 b α T)
    (herm _) hw (by linarith) (by linarith)
  exact regular fun i j => height_norm ((hl i j).trans u)

def Condition (P : Profile p) (h b : ℕ) := ∀ (T : Trap p) (j : Fin p.n), Within h (assembled P T j) b

theorem spectral_condition {s₁ γ : ℝ}
    (hα : 0 ≤ SpectralSampler.alpha P) (hg : 0 < γ)
    (hs : ∀ (T : Trap p) (j : Fin p.n), LDL.SpectralBound (block ⟨0,T,0⟩ P j) s₁)
    (hm : γ ≤ SpectralSampler.base P - SpectralSampler.alpha P*s₁^2)
    (hf : LDL.Ready p.mBar p.tau 64 γ (SpectralSampler.base P) (SpectralSampler.alpha P))
    (u : LDL.sizeLimit (γ/2) (SpectralSampler.base P+γ/2) ≤ 2^h) :
    Condition P (h+65) 0 :=
  fun T j => spectral hα hg (hs T j) hm hf u

theorem unconditional (P : Profile p) : Condition P 0 p.mBar := fun _ _ => all _

end Precision
end ExpLUTSaved.Uniform
