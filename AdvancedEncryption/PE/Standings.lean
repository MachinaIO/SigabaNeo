import PE.ExpLUT
import PE.RingBTVW
import SigabaNeo.Standings

/-!
# Comparing the two implementations

ExpLUT and RingBTVW are `sigaba submission`s to the growing-branching-program problem
(`GrowingBranchingPE`). The problem fixes the predicates (the programs, as their table words), so
both are submissions to the same primitive with the same registry, and the harness ranks them on
one board (`standings`): both are valid at the initial strengths of the problem's registry, and
ExpLUT claims the smaller largest cost (`n^26` against `n^48`), so it ranks first (`ranked_eq`).
-/

namespace AdvancedEncryption.PE.BranchingProgram.Growing

open SigabaNeo

variable (S : ℕ) (hS : 0 < S)

theorem expLUT_valid :
    (ExpLUT.LayerFamily.submission S hS).Valid (Registry.initial (GrowingBranchingPE.assumptions S hS)) :=
  ExpLUT.LayerFamily.submission_valid S hS

theorem ringBTVW_valid :
    (RingBTVW.LayerProgram.submission S hS).Valid
      (Registry.initial (GrowingBranchingPE.assumptions S hS)) :=
  RingBTVW.LayerProgram.submission_valid S hS

/-- ExpLUT's largest claimed cost is below RingBTVW's. -/
theorem expLUT_maxCost_lt :
    (ExpLUT.LayerFamily.submission S hS).maxCost <
      (RingBTVW.LayerProgram.submission S hS).maxCost := by
  have hE : (ExpLUT.LayerFamily.submission S hS).maxCost ≤
      ((Growth.polynomial 26 (by decide) : Growth) : CostRate) :=
    Finset.sup_le fun a _ => by
      cases a
      · show ((Growth.polynomial 25 (by decide) : Growth) : CostRate) ≤ _; decide
      all_goals show ((Growth.polynomial 26 (by decide) : Growth) : CostRate) ≤ _; decide
  have hR : ((Growth.polynomial 48 (by decide) : Growth) : CostRate) ≤
      (RingBTVW.LayerProgram.submission S hS).maxCost :=
    (Finset.le_sup (f := (RingBTVW.LayerProgram.submission S hS).cost)
      (Finset.mem_univ (PredicateEncryption.Alg.dec : (RingBTVW.LayerProgram.problem S hS).Alg)) :)
  exact lt_of_le_of_lt hE (lt_of_lt_of_le (by decide) hR)

/-- The problem's requirements, as the standings enumerate them. -/
noncomputable instance : Fintype (GrowingBranchingPE S hS).PropIndex :=
  inferInstanceAs (Fintype PredicateEncryption.Req)

/-- ExpLUT's entry on the problem's board. -/
noncomputable def expLUTEntry :
    CheckedSubmission (GrowingBranchingPE S hS) (GrowingBranchingPE.registry S hS) :=
  ExpLUT.LayerFamily.checkedSubmission S hS

/-- RingBTVW's entry on the problem's board. -/
noncomputable def ringBTVWEntry :
    CheckedSubmission (GrowingBranchingPE S hS) (GrowingBranchingPE.registry S hS) :=
  RingBTVW.LayerProgram.checkedSubmission S hS

/-- The board of the problem at the initial strengths of its registry, with both submissions. -/
noncomputable def standings : Standings (GrowingBranchingPE S hS) (GrowingBranchingPE.registry S hS)
    where
  strength := Registry.initial (GrowingBranchingPE.assumptions S hS)
  entries := [expLUTEntry S hS, ringBTVWEntry S hS]

/-- Both submissions are eligible, and ExpLUT ranks first. -/
theorem ranked_eq : (standings S hS).ranked = [expLUTEntry S hS, ringBTVWEntry S hS] := by
  have hle : (expLUTEntry S hS).submission.maxCost ≤ (ringBTVWEntry S hS).submission.maxCost :=
    (expLUT_maxCost_lt S hS).le
  have v₁ : (expLUTEntry S hS).submission.Valid (standings S hS).strength := expLUT_valid S hS
  have v₂ : (ringBTVWEntry S hS).submission.Valid (standings S hS).strength := ringBTVW_valid S hS
  unfold Standings.ranked rankSubmissions eligibleSubmissions
  rw [show (standings S hS).entries = [expLUTEntry S hS, ringBTVWEntry S hS] from rfl]
  simp only [List.filter_cons, v₁, v₂, decide_true, if_true, List.filter_nil]
  simp [List.mergeSort, List.merge, hle]

end AdvancedEncryption.PE.BranchingProgram.Growing
