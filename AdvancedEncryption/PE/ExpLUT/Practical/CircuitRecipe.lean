import PE.ExpLUT.Practical.CircuitSetupCost
import PE.ExpLUT.Practical.CircuitNoiseStages

/-! Entry point for the actual project Setup stage, including a finite
description with no host-language functions as instructions. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Recipe
open CoinLoader.Gates FinitePE Net
noncomputable section
open SetupNet
theorem setupBody {p : Params} (H : FinitePE.Fits p) (f : CDT.Factors) :
    ∃ b : Body (setupBits p + work p f), b.steps.length ≤ work p f ∧
      b.outputs.length = (masterCode H).bits ∧
      ∀ x t : List Bool, x.length ≤ 0 → t.length = setupBits p →
        eval x (emit b) t = (SetupNet.stage H f).eval x t :=
  generate (run := FinitePE.setup p f) (plan H f)


theorem core_setup {p : Params} (H : FinitePE.Fits p) (P : SpectralSampler.Profile p)
    (f : BlockSampler.Factors) (D : BlockSampler.Tables p) :
    ∃ C : Circuit (FinitePE.core H P f D).setup,
      C.cells = setupBits p + work p f + 1 ∧
      C.gates.length ≤ work p f*3+((masterCode H).bits+1) ∧
      (program C).compile.cost ≤ charge H f := by
  obtain ⟨C,a,b,h,_⟩ := realize H f
  exact ⟨C,a,b,h⟩

end
end ExpLUTSaved.Recipe
