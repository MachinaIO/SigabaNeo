import PE.ExpLUT.Family.LayerParameters
import PE.ExpLUT.Prog.Circular
import PE.GrowingBranchingProblem

namespace AdvancedEncryption.ExpLUT.LayerFamily

open SigabaNeo SigabaNeo.Lattices Prog PE.BranchingProgram

/-- The shape fixes the number of states. The circular Ring-LWE instance shares
the ring, modulus, plain samples and helper indices of the indexed setup. -/
noncomputable def latticeParameters (S n : ℕ) : CircularRingLWE.Params :=
  circParamsD (dimensions (address S) n)

/-- The submission selects the parameters and initial strength together. -/
noncomputable def problemSchedule (S : ℕ) : Growing.Schedule CircularRingLWE.Params :=
  ⟨latticeParameters S, growth(2 ^ (7 * κ))⟩

noncomputable def premise (S : ℕ) : Premise Growing.GrowingBranchingPE.registry :=
  let θ := problemSchedule S
  Growing.GrowingBranchingPE.premise.circularRingLWE θ Subst.identity θ.strength

theorem pointwise_budget (S : ℕ) (h : (premise S).Holds) :
    ∀ᶠ n in Filter.atTop, PE.PointwiseHard
      (Growing.GrowingBranchingPE.registry.problem (premise S).n (premise S).θ n) (6*n) := by
  simp only [Premise.Holds, premise, Growing.GrowingBranchingPE.premise.circularRingLWE,
    Subst.eval_identity] at h
  exact PE.eventually_pointwiseHard h 6 (by decide) (by dsimp [problemSchedule]; decide)

end AdvancedEncryption.ExpLUT.LayerFamily
