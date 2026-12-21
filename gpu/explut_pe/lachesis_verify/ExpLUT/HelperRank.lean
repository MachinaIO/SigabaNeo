import ExpLUT.HelperTargets
import ExpLUT.ProgressReplay

/-! A potential for all four backward branches. Only memory instructions can increase it. The preamble is issued separately. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


def masked (L : Nat) := List.replicate (entry L) Checked.impossible ++ mainBody L

def rank (L pc : Nat) :=
  7000 + min (pc-clearPC L) 1 * 9 + min (pc-(if L = 4 then 1454 else 1748)) 1 * 9 +
    min (pc-(if L = 4 then 1472 else 1758)) 20 * 127 +
    min (pc-(if L = 4 then 3967 else 4251)) 17 * 127 - pc

end Helper
open Helper

theorem helper_rank {L : Nat} (shape : L = 4 ∨ L = 7) :
    Checked.ranked (Helper.rank L) (masked L) = true ∧
    (∀ pc, Helper.rank L (pc+1) < Helper.rank L pc + 128) ∧ Helper.rank L (entry L) ≤ 7000 ∧
    Checked.Mask (program L) (masked L) := by
  refine ⟨?_,?_,?_,?_⟩
  · rcases shape with rfl|rfl <;> decide +kernel
  · intro pc
    rcases shape with rfl|rfl <;> simp [Helper.rank,clearPC] <;> omega
  · rcases shape with rfl|rfl <;> decide
  · have size : (lead L).length = entry L := by rcases shape with rfl|rfl <;> rfl
    unfold masked program
    refine ⟨by simp [size],?_⟩
    intro pc
    by_cases h : pc < entry L
    · right
      rw [List.getElem?_append_left (by simpa using h)]
      simp [h]
    · left
      rw [List.getElem?_append_right (by simp; omega),List.getElem?_append_right (by omega),
        List.length_replicate,size]

#print axioms helper_rank
end ExpLUT
