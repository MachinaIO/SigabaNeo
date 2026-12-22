import PE.RingBTVW.Registry
import PE.RingBTVW.LayerNoise
import PE.GrowingBranchingProblem

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Lattices Family PE.BranchingProgram

inductive Hybrid where
  | three | five
  deriving DecidableEq

/-- Both hybrids use the indexed ring of the encryption machine. Hybrid five
also uses its number of public columns. -/
def latticeParameters (shape : ℕ × Hybrid) (n : ℕ) : RingLWE.Params :=
  let m := parameterIndex shape.1 n
  match shape.2 with
  | .three => params3 (degree m) (2^modulusBits m) (digits m) (.cbd 16)
  | .five => params5 (degree m) (2^modulusBits m) (digits m) (Fin (columns m)) (.cbd 16)

/-- Each hybrid selects a schedule in the problem's Ring-LWE family. -/
noncomputable def problemSchedule (S : ℕ) (j : Hybrid) : Growing.Schedule RingLWE.Params :=
  ⟨latticeParameters (S, j), growth(2 ^ (8 * κ))⟩

noncomputable def premise (S : ℕ) (j : Hybrid) : Premise Growing.GrowingBranchingPE.registry :=
  let θ := problemSchedule S j
  Growing.GrowingBranchingPE.premise.ringLWE θ Subst.identity θ.strength

theorem pointwise_budget (S : ℕ) (j : Hybrid) (h : (premise S j).Holds) :
    ∀ᶠ n in Filter.atTop, PE.PointwiseHard (decisionProblem (latticeParameters (S,j) n)) (7*n) := by
  change Hard (fun n ↦ decisionProblem (latticeParameters (S,j) (Subst.identity.eval n)))
    (problemSchedule S j).strength at h
  simp only [Subst.eval_identity] at h
  exact PE.eventually_pointwiseHard h 7 (by decide) (by dsimp [problemSchedule]; decide)

end AdvancedEncryption.RingBTVW.LayerProgram
