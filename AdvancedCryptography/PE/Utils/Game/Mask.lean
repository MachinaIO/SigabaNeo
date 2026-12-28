import PE.Utils.Game.UntilBad

/-!
# Authorized key queries answered by the empty word

`Spec.mask sp ax` answers a key query that is authorized for the selected attribute (read from the
secret through `ax`) with the empty word instead of `sp.key`; it still raises `bad`. When `bad`
stays down almost surely in the experiment of `sp`, the masked experiment has the same observable
law (`obs_mask_of_noBad`, identical until bad).
-/

namespace AdvancedCryptography.PE.Generic

open SigabaNeo Cslib Cslib.Probability

variable {U : Universe} {Sig : Type}

/-- The challenger `sp` with every authorized key query answered by the empty word: the attribute
of the secret `σ` is `ax σ`. -/
noncomputable def Spec.mask (sp : Spec U Sig) (ax : Sig → U.Attr) : Spec U Sig :=
  { sp with key := fun σ w => if sp.auth w (ax σ) then PMF.pure [] else sp.key σ w }

/-- **Masking is invisible when `bad` stays down**: if every run of the experiment of `sp` keeps
`bad` down, the masked experiment has the same observable law. -/
theorem obs_mask_of_noBad {α : Type} (sp : Spec U Sig) (ax : Sig → U.Attr)
    (hax : ∀ x, ∀ σ ∈ (sp.setup x).support, ax σ = x)
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α)
    (hbad : ∀ r ∈ (ProbOracleComp.runWith (oracle sp) program ({} : GState U Sig)).support,
      r.2.bad = false) :
    (ProbOracleComp.runWith (oracle (sp.mask ax)) program ({} : GState U Sig)).map obs =
      (ProbOracleComp.runWith (oracle sp) program ({} : GState U Sig)).map obs := by
  have hkey : ∀ x, ∀ σ ∈ (sp.setup x).support, ∀ C, sp.auth C x = false →
      (sp.mask ax).key σ C = sp.key σ C := by
    intro x σ hσ C hC
    simp only [Spec.mask, hax x σ hσ, hC, Bool.false_eq_true, ite_false]
  have hgood := obs_until_bad sp (sp.mask ax) rfl rfl rfl rfl hkey program
  set μ := (ProbOracleComp.runWith (oracle (sp.mask ax)) program ({} : GState U Sig)).map obs
  set ν := (ProbOracleComp.runWith (oracle sp) program ({} : GState U Sig)).map obs
  have hν : ∀ o, o.2.2.2 = true → ν o = 0 := by
    intro o ho
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨r, hr, rfl⟩ := hmem
    have := hbad r hr
    simp [obs, this] at ho
  set G : Set (α × Option U.Attr × Option U.Msg × Bool) := {o | o.2.2.2 = false}
  have hνG : ν.toOuterMeasure G = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro o ho
    by_contra hn
    have : o.2.2.2 = true := by simpa [G] using hn
    exact (PMF.mem_support_iff _ _).mp ho (hν o this)
  have hμG : μ.toOuterMeasure G = 1 := by
    rw [← hνG, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    by_cases ho : o ∈ G
    · rw [Set.indicator_of_mem ho, Set.indicator_of_mem ho]; exact hgood o ho
    · rw [Set.indicator_of_notMem ho, Set.indicator_of_notMem ho]
  have hμ : ∀ o, o.2.2.2 = true → μ o = 0 := by
    intro o ho
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    have := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mp hμG hmem
    simp [G, ho] at this
  ext o
  cases hb : o.2.2.2
  · exact hgood o hb
  · rw [hμ o hb, hν o hb]

end AdvancedCryptography.PE.Generic
