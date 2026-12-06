import PE.Impl.ExpLUT.Asymptotic.Parameters
import PE.Impl.ExpLUT.Prog.Circular

/-! # Circular Ring-LWE premise at the growing ExpLUT dimensions -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Lattices Prog Filter

/-- The reduction uses a quadratic simulation loss and six bits per index, including the public header.
The seventh bit per index supplies the strict margin needed for eventual pointwise hardness. -/
def requiredStrength : Growth := ⟨7, 1, 0, by decide, Or.inl (by decide)⟩

noncomputable def assumption : Assumption :=
  CircularRingLWE.decision (fun (_ : Unit) n => circParamsD (dims n)) (fun _ => requiredStrength)

noncomputable def registry := Registry.of fun (_ : Unit) => assumption

noncomputable def premise : Premise registry := ⟨(), (), Subst.identity, requiredStrength⟩

theorem premise_valid : premise.Valid (Registry.initial fun (_ : Unit) => assumption) := by
  change requiredStrength.covers Subst.identity requiredStrength
  exact Or.inr ⟨by norm_num [requiredStrength, Subst.identity], Or.inr ⟨by norm_num [requiredStrength, Subst.identity],
    (Growth.coeffLe_iff _ _ _ requiredStrength.c_pos).mpr (by simp [Growth.substCoeff, Subst.identity])⟩⟩

theorem eventually_six_bits (h : premise.Holds) :
    ∀ᶠ n in atTop, PE.PointwiseHard (assumption.problem () n) (6*n) := by
  change Hard (fun n => assumption.problem () (Subst.identity.eval n)) requiredStrength at h
  simp only [Subst.eval_identity] at h
  exact PE.eventually_pointwiseHard h 6 (by decide) (by decide)

end AdvancedEncryption.ExpLUT.Asymptotic
