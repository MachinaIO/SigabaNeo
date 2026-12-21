import ExpLUT.ProjectCode

/-! Potential for the sixteen coefficient iterations and final update. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def mask := List.replicate 147 Checked.impossible ++ program
def potential (pc : Nat) := MulStage.potential 4 pc + min (pc-149) 1 * 600

end Projection
open Projection

theorem projection_rank {before : Code} (len : before.length = 147) :
    Checked.ranked potential Projection.mask = true ∧
    (∀ pc, potential (pc+1) < potential pc + 3100) ∧ potential 147 ≤ 5000 ∧
    Checked.Mask (before ++ program) Projection.mask ∧
    Projection.mask.drop 147 = program ∧ MulStage.Targets 4 Projection.mask ∧
    MulTail.Targets 4 Projection.mask := by
  refine ⟨?_,?_,by decide,?_,rfl,?_,?_⟩
  · decide +kernel
  · intro pc
    have rise := (stage_rank (L := 4) (before := List.replicate (MulStage.startPC 4)
      Checked.impossible) (Or.inl rfl) (by simp)).2.1 pc
    unfold potential; omega
  · unfold Projection.mask
    refine ⟨by simp only [List.length_append,List.length_replicate,len],?_⟩
    intro pc
    by_cases h : pc < 147
    · right
      rw [List.getElem?_append_left (by simpa using h)]
      rw [List.getElem?_replicate,ite_eq_left h]
    · left
      rw [List.getElem?_append_right (by simp; omega),List.length_replicate]
      symm
      rw [List.getElem?_append_right (by omega),len]
  · exact ⟨rfl,rfl,rfl,by simp,by simp⟩
  · constructor <;> rfl

#print axioms projection_rank
end ExpLUT
