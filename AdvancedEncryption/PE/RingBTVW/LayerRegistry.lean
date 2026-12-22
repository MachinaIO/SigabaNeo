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

def premiseStrength : Growth := ⟨8, 1, 0, by decide, Or.inl (by decide)⟩

noncomputable def assumptions (_ : Unit) : Assumption :=
  RingLWE.decision latticeParameters (fun _ => premiseStrength)

noncomputable abbrev registry := Registry.of assumptions

def premise (S : ℕ) (j : Hybrid) : Premise registry := ⟨(), (S,j), Subst.identity, premiseStrength⟩

theorem premise_valid (S : ℕ) (j : Hybrid) :
    (premise S j).Valid (Registry.initial assumptions) := by
  change premiseStrength.covers Subst.identity premiseStrength
  decide +kernel

theorem pointwise_budget (S : ℕ) (j : Hybrid) (h : (premise S j).Holds) :
    ∀ᶠ n in Filter.atTop, PE.PointwiseHard (decisionProblem (latticeParameters (S,j) n)) (7*n) := by
  change Hard (fun n => decisionProblem (latticeParameters (S,j) (Subst.identity.eval n))) premiseStrength at h
  simp only [Subst.eval_identity] at h
  exact PE.eventually_pointwiseHard h 7 (by decide) (by decide)

/-- This family's parameters of hybrid `j` with its strength, as a shape of the problem's
Ring-LWE. -/
noncomputable def problemSchedule (S : ℕ) (j : Hybrid) : Growing.Schedule RingLWE.Params :=
  ⟨latticeParameters (S, j), premiseStrength⟩

/-- The problem-local premise is exactly the premise used by this implementation. -/
theorem premise_holds_iff (S : ℕ) (j : Hybrid) : (premise S j).Holds ↔
    (Growing.GrowingBranchingPE.premise.ringLWE (problemSchedule S j)
      Subst.identity premiseStrength).Holds := by
  rfl

end AdvancedEncryption.RingBTVW.LayerProgram
