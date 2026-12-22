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

/- The problem must accept any submitted schedule. Check both the actual game at
each size and the initial strength, independently of the two entries below. -/
section
open SigabaNeo.Lattices

example (θ : Schedule CircularRingLWE.Params) (n : ℕ) :
    (GrowingBranchingPE.assumptions 0).problem θ n = (CircularRingLWE.Game (θ.params n)).problem ∧
    (GrowingBranchingPE.assumptions 0).H θ = θ.strength :=
  ⟨rfl, rfl⟩

example (θ : Schedule RingLWE.Params) (n : ℕ) :
    (GrowingBranchingPE.assumptions 1).problem θ n = (RingLWE.Game (θ.params n)).problem ∧
    (GrowingBranchingPE.assumptions 1).H θ = θ.strength :=
  ⟨rfl, rfl⟩

end

theorem expLUT_valid :
    ExpLUT.LayerFamily.submission.data.Valid (Registry.initial GrowingBranchingPE.assumptions) :=
  ExpLUT.LayerFamily.submission_valid

theorem ringBTVW_valid :
    RingBTVW.LayerProgram.submission.data.Valid
      (Registry.initial GrowingBranchingPE.assumptions) :=
  RingBTVW.LayerProgram.submission_valid

/-- ExpLUT's largest claimed cost is below RingBTVW's. -/
theorem expLUT_maxCost_lt :
    ExpLUT.LayerFamily.submission.data.maxCost <
      RingBTVW.LayerProgram.submission.data.maxCost := by
  have hE : ExpLUT.LayerFamily.submission.data.maxCost ≤
      ((Growth.polynomial 26 (by decide) : Growth) : CostRate) :=
    Finset.sup_le fun a _ => by
      cases a
      · show ((Growth.polynomial 25 (by decide) : Growth) : CostRate) ≤ _; decide
      all_goals show ((Growth.polynomial 26 (by decide) : Growth) : CostRate) ≤ _; decide
  have hR : ((Growth.polynomial 48 (by decide) : Growth) : CostRate) ≤
      RingBTVW.LayerProgram.submission.data.maxCost :=
    (Finset.le_sup (f := RingBTVW.LayerProgram.submission.data.cost)
      (Finset.mem_univ (PredicateEncryption.Alg.dec : GrowingBranchingPE.Alg)) :)
  exact lt_of_le_of_lt hE (lt_of_lt_of_le (by decide) hR)

/-- The problem's requirements, as the standings enumerate them. -/
noncomputable instance : Fintype GrowingBranchingPE.PropIndex :=
  inferInstanceAs (Fintype PredicateEncryption.Req)

/-- ExpLUT's entry on the problem's board. -/
noncomputable def expLUTEntry :
    CheckedSubmission GrowingBranchingPE GrowingBranchingPE.registry :=
  ExpLUT.LayerFamily.checkedSubmission

/-- RingBTVW's entry on the problem's board. -/
noncomputable def ringBTVWEntry :
    CheckedSubmission GrowingBranchingPE GrowingBranchingPE.registry :=
  RingBTVW.LayerProgram.checkedSubmission

/-- The board of the problem at the initial strengths of its registry, with both submissions. -/
noncomputable def standings : Standings GrowingBranchingPE GrowingBranchingPE.registry
    where
  strength := Registry.initial GrowingBranchingPE.assumptions
  entries := [expLUTEntry, ringBTVWEntry]

/-- Both submissions are eligible, and ExpLUT ranks first. -/
theorem ranked_eq : standings.ranked = [expLUTEntry, ringBTVWEntry] := by
  have hle : expLUTEntry.submission.maxCost ≤ ringBTVWEntry.submission.maxCost :=
    (expLUT_maxCost_lt).le
  have v₁ : expLUTEntry.submission.Valid standings.strength := expLUT_valid
  have v₂ : ringBTVWEntry.submission.Valid standings.strength := ringBTVW_valid
  unfold Standings.ranked rankSubmissions eligibleSubmissions
  rw [show standings.entries = [expLUTEntry, ringBTVWEntry] from rfl]
  simp only [List.filter_cons, v₁, v₂, decide_true, ite_true, List.filter_nil]
  simp [List.mergeSort, List.merge, hle]

end AdvancedEncryption.PE.BranchingProgram.Growing
