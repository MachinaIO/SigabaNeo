import ExpLUT.MulLane
import ExpLUT.ProgressReplay

/-! Only the accumulator-to-exit suffix is ranked here. The rank grows at a store in the wipe and at seven private loads in the inverse loop. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)


def mask (L : Nat) := List.replicate (beginPC L) Checked.impossible ++ program L

def potential (L pc : Nat) := 5000 + min (pc-(clearPC L+1)) 1 * 8 +
    min (pc-invPC L) 7 * 127 - pc

end MulTail
open MulTail

theorem mul_rank {L : Nat} {pre : Code} (shape : L=4 ∨ L=7) (len : pre.length = beginPC L) :
    Checked.ranked (potential L) (mask L) = true ∧
    (∀ pc, potential L (pc+1) < potential L pc + 128) ∧ potential L (beginPC L) ≤ 5000 ∧
    Checked.Mask (pre ++ program L) (mask L) ∧ Targets L (mask L) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases shape with rfl|rfl <;> decide +kernel
  · intro pc
    rcases shape with rfl|rfl <;> simp [potential,clearPC,invPC] <;> omega
  · rcases shape with rfl|rfl <;> decide
  · unfold mask
    refine ⟨by simp [len],?_⟩
    intro pc
    by_cases h : pc < beginPC L
    · right
      rw [List.getElem?_append_left (by simpa using h)]
      simp [h]
    · left
      rw [List.getElem?_append_right (by simp; omega),List.getElem?_append_right (by omega),
        List.length_replicate,len]
  · rcases shape with rfl|rfl <;> constructor <;> rfl

#print axioms mul_rank
end ExpLUT
