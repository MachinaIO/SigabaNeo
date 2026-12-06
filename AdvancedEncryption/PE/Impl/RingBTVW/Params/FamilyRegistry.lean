import PE.Impl.RingBTVW.Registry
import PE.Impl.RingBTVW.Params.FamilyConf

/-! # Decision Ring-LWE premises at the two hybrid sample counts -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Lattices AdvancedEncryption.PE

inductive Hybrid where
  | three | five
  deriving DecidableEq

def parameters : Hybrid → ℕ → RingLWE.Params
  | .three, n => params3 (degree n) (2^modulusBits n) (digits n) (.cbd 16)
  | .five, n => params5 (degree n) (2^modulusBits n) (digits n) (Fin (columns n)) (.cbd 16)

/-- Coefficient eight leaves one bit per index beyond the finite budget for the internal game. -/
def strength : Growth := ⟨8, 1, 0, by decide, Or.inl (by decide)⟩

noncomputable def assumptions (_ : Unit) := RingLWE.decision parameters (fun _ => strength)

noncomputable abbrev registry := Registry.of assumptions

def premise (j : Hybrid) : Premise registry := ⟨(), j, Subst.identity, strength⟩

theorem valid (j : Hybrid) : (premise j).Valid (Registry.initial assumptions) := by
  change strength.covers Subst.identity strength
  decide +kernel

theorem finite_budget (j : Hybrid) (h : (premise j).Holds) :
    ∀ᶠ n in Filter.atTop, PointwiseHard (decisionProblem (parameters j n)) (7*n) := by
  change Hard (fun n => decisionProblem (parameters j (Subst.identity.eval n))) strength at h
  simp only [Subst.eval_identity] at h
  exact eventually_pointwiseHard h 7 (by decide) (by decide)

end AdvancedEncryption.RingBTVW.Family
