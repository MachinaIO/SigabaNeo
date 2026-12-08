import PE.RingBTVW.LayerRowThreeProgram
import PE.RingBTVW.Prog.ChalITime

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape PE.Generic PE.BranchingProgram Family RingBTVW.Prog

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

private abbrev cleared := setTapes (fun _ : Fin 634 => []) ((List.finRange 634).filter (· != 0))

private theorem cleared_lengths (l : Fin 634 → ℕ) :
    cleared.lenBoundT l ≤ io2 (R := 632) (cleared.lenBoundT l 0) 0 0 := by
  intro i
  by_cases h : i = 0
  · subst i; exact le_rfl
  · have hi : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [cleared,setTapes_lengths,io2,h,hi]

theorem selector_width (S t : ℕ) (j : Step) (l : Fin 634 → ℕ) :
    (rowSelector S t j).lenBoundT l ≤ io2 (R := 632) ((rowSelector S t j).lenBoundT l 0) 0 0 := by
  cases j <;> apply cleared_lengths

theorem answer_width (S t : ℕ) (l : Fin 634 → ℕ) :
    (selectedKeyProgram S t).lenBoundT l ≤ io2 (R := 632) ((selectedKeyProgram S t).lenBoundT l 0) 0 0 := by
  apply cleared_lengths

/-- Pointwise component bounds for the executable challenger at the parser's actual input
capacity. The clocks and state counts of this family have separate asymptotic obligations. -/
noncomputable def rowBounds (S t : ℕ) (hS : 0 < S) (j : Step)
    (z : Rows S (t+1) j × Rows S (t+1) j) :
    CompBoundsP (rowComponents S t hS j z) (predicateBound S (t+1)) (rowBits S (t+1) j) := by
  let n := t+1
  let cd := selectedCodes S t hS
  let W := rowBits S n j
  let setup := rowSelector S t j
  let secret := setup.lenBoundT (io2 (stateBound cd W) cd.nA 0) 0
  let p := fixLen (publicCodec n (digit_capacity (parameterIndex S n)) (config (parameterIndex S n) (predicateBound S n)))
  let inputs := io2 (R := 632) (sigBound cd W) (predicateBound S n) 0
  let cut := fixLen (selectedPrefix S t)
  let shift := shiftOffset S n
  let M := sigBound cd W + cd.nM + cut + shift
  refine ⟨secret,p,(selectedKeyProgram S t).lenBoundT inputs 0,1,2*(M+shift+1),
    selector_width S t j _,?_,answer_width S t _,?_,?_⟩
  · exact lenBoundT_liftP_le (by decide : 1 ≤ 632) (.prog (readPublic p)) (read_public_bounds p secret).1.le
  · exact lenBoundT_liftP_le (by decide : 2 ≤ 632) (.prog (Authorization.program S n))
      (Authorization.output_width S n _).le
  · apply lenBoundT_liftP_le (by decide : 5 ≤ 632) (chalBodyP cut shift)
    apply len_chalBodyP cut shift (S := M) (by dsimp [M]; omega) (by dsimp [M]; omega)
    change io2 (R := 5) (sigBound cd W) cd.nM 0 ≤ XProg.shp (6 : Fin 7) 0 M
    intro i
    fin_cases i <;> simp [io2,XProg.shp,M] <;> omega

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
