import ExpLUT.MulWork

/-! Fuel potential for a final update. The untraversed prefix is masked. The only increasing edges cross a verified memory instruction. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def mask (L : Nat) := List.replicate (startPC L) Checked.impossible ++ (stage L ++ MulTail.program L)
def potential (L pc : Nat) := 5000 + min (pc-(zeroPC L+3)) 1 * 9 +
  min (pc-(fwdPC L+3)) 4 * 800 +
  (if L=4 then 0 else min (pc-(clearPC+3)) 1 * 9 + min (pc-(pointPC+4)) 1 * 825) +
  min (pc-(MulTail.clearPC L+1)) 1 * 9 + min (pc-MulTail.invPC L) 1 * 825 - pc

end MulStage
open MulStage

private theorem rise (a k pc : Nat) : min (pc+1-a) k ≤ min (pc-a) k + 1 := by omega

theorem stage_rank {L : Nat} {before : Code} (shape : L=4 ∨ L=7) (len : before.length = startPC L) :
    Checked.ranked (potential L) (MulStage.mask L) = true ∧
    (∀ pc, potential L (pc+1) < potential L pc + 2500) ∧ potential L (startPC L) ≤ 5000 ∧
    Checked.Mask ((before ++ stage L) ++ MulTail.program L) (MulStage.mask L) ∧
    Targets L (MulStage.mask L) ∧ MulTail.Targets L (MulStage.mask L) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rcases shape with rfl|rfl <;> decide +kernel
  · intro pc
    have a := rise (zeroPC L+3) 1 pc
    have b := rise (fwdPC L+3) 4 pc
    have c := rise (clearPC+3) 1 pc
    have d := rise (pointPC+4) 1 pc
    have e := rise (MulTail.clearPC L+1) 1 pc
    have f := rise (MulTail.invPC L) 1 pc
    unfold potential
    split <;> omega
  · rcases shape with rfl|rfl <;> decide
  · unfold MulStage.mask
    rw [List.append_assoc]
    refine ⟨by simp [len],?_⟩
    intro pc
    by_cases h : pc < startPC L
    · right
      rw [List.getElem?_append_left (by simpa using h)]
      simp [h]
    · left
      rw [List.getElem?_append_right (by simp; omega),List.length_replicate]
      symm
      rw [List.getElem?_append_right (by omega),len]
  · rcases shape with rfl|rfl
    · exact ⟨rfl,rfl,rfl,by simp,by simp⟩
    · exact ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  · rcases shape with rfl|rfl <;> constructor <;> rfl

#print axioms stage_rank
end ExpLUT