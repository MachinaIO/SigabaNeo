import PE.ExpLUT
import PE.RingBTVW
import SigabaNeo.Standings

namespace AdvancedEncryption.PE.BranchingProgram.Growing

open SigabaNeo

instance (S : ℕ) (hS : 0 < S) : Fintype (primitive S hS).PropIndex := by
  change Fintype PE.PropIndex
  exact ⟨{.correctness, .attributeHiding, .expressiveness}, by intro i; cases i <;> decide⟩

variable (S : ℕ) (hS : 0 < S)

noncomputable def expLUTStandings : Standings (primitive S hS) ExpLUT.LayerFamily.registry :=
  Standings.submit ⟨Registry.initial ExpLUT.LayerFamily.assumptions, []⟩
    (ExpLUT.LayerFamily.checkedSubmission S hS)

noncomputable def ringBTVWStandings : Standings (primitive S hS) RingBTVW.LayerProgram.registry :=
  Standings.submit ⟨Registry.initial RingBTVW.LayerProgram.assumptions, []⟩
    (RingBTVW.LayerProgram.checkedSubmission S hS)

/-- Rank both implementations with the initial strengths of their respective registries. -/
noncomputable def standings :=
  Standings.rankedTogether (P := primitive S hS)
    [⟨_, ringBTVWStandings S hS⟩, ⟨_, expLUTStandings S hS⟩]

theorem standings_eq : standings S hS =
    [⟨_, ExpLUT.LayerFamily.checkedSubmission S hS⟩, ⟨_, RingBTVW.LayerProgram.checkedSubmission S hS⟩] := by
  have expValid : (ExpLUT.LayerFamily.checkedSubmission S hS).submission.Valid _ :=
    ExpLUT.LayerFamily.submission_valid S hS
  have ringValid : (RingBTVW.LayerProgram.checkedSubmission S hS).submission.Valid _ :=
    RingBTVW.LayerProgram.submission_valid S hS
  have cheaper : (ExpLUT.LayerFamily.checkedSubmission S hS).submission.N <
      (RingBTVW.LayerProgram.checkedSubmission S hS).submission.N := by
    change (Growth.polynomial 27 (by decide) : CostRate) < (Growth.polynomial 49 (by decide) : CostRate)
    decide
  simp [standings, ringBTVWStandings, expLUTStandings, Standings.submit, Standings.rankedTogether,
    eligibleSubmissions, ringValid, expValid, not_le_of_gt cheaper]

end AdvancedEncryption.PE.BranchingProgram.Growing
