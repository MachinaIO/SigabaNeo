import PE.ExpLUT.MP12.KeySplit
import PE.ExpLUT.ReductionKeyMath

/-!
# Attribute hiding of the finite Gaussian implementation

The real and simulated keys may differ statistically. Their public
reference depends on the public key and the query only. Both costs
are charged at every query under the original assumption.
-/

namespace AdvancedCryptography.ExpLUT.Hide

open SigabaNeo.Primitives
open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram AdvancedCryptography.PE.BranchingProgram.Growing Dim Arch Filter

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem attributeHidingField (u : Submission GrowingBranchingPE GrowingBranchingPE.registry)
    (hg : u.circuit = explut) (hu : u.uses = [])
    (hdeps : u.deps PredicateEncryption.Req.attributeHiding =
      [GrowingBranchingPE.premise.CircularRingLWE (Regime.regime Sw) Subst.identity
        (powTarget 28)])
    (hs : SetupSpec) (hk : KeyGenSpec) (he : EncSpec) (hsim : SimSpec)
    (heff : MP12.EfficientK (Red.keyR Sw Growing.width_pos)) :
    Proves u PredicateEncryption.Req.attributeHiding := by
  obtain ⟨us, gr, dp, paper, circuits⟩ := u
  simp only at hg hu hdeps
  subst hg hu
  intro h hd I _
  refine MP12.attributeHiding_key
    (impl := Submission.impl ⟨[], explut, dp, paper, circuits⟩ h)
    (keyS := keySG) (keyW := keyWI) (keyR := Red.keyR Sw Growing.width_pos) ?_ ?_ ?_ heff
    (fun d hdm => hd d (show d ∈ dp PredicateEncryption.Req.attributeHiding from hdeps ▸ hdm)) I
  · filter_upwards [eventually_ge_atTop 1] with κ hκ
    obtain ⟨t,rfl⟩ : ∃ t, κ = t+1 := ⟨κ-1, by omega⟩
    exact laws_of_specs (fun _ _ => rfl) hs hk he hsim t
  · filter_upwards [eventually_ge_atTop 1] with κ hκ
    obtain ⟨t,rfl⟩ : ∃ t, κ = t+1 := ⟨κ-1, by omega⟩
    intro _ v hv C _
    rw [← SigabaNeo.ofReal_one_div_two_pow]
    exact keySG_close t v hv C
  · filter_upwards [eventually_ge_atTop 1] with κ hκ
    obtain ⟨t,rfl⟩ : ∃ t, κ = t+1 := ⟨κ-1, by omega⟩
    intro inst x cs _ C hC
    rw [← SigabaNeo.ofReal_one_div_two_pow]
    exact Red.keyR_close t inst (x,cs) C hC

end AdvancedCryptography.ExpLUT.Hide
