import ExpLUT.SeedCode
import ExpLUT.ReduceRank

/-! The clear loop adds a single rise across the first local pair store. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


end Projection
open Projection

theorem seed_rank {before : Code} (len : before.length = 39) :
    Checked.ranked fuel4 mask4 = true ∧ (∀ pc, fuel4 (pc+1) < fuel4 pc + 181) ∧
    fuel4 39 ≤ 5000 ∧ Checked.Mask (before ++ start4) mask4 ∧
    mask4.drop 39 = start4 ∧ Projection.Targets mask4 := by
  refine ⟨?_,?_,by decide,?_,rfl,?_⟩
  · decide +kernel
  · intro pc
    by_cases a : pc<115
    · by_cases b : pc=114
      · subst pc; decide
      · unfold fuel4; rw [ite_eq_left (by omega),ite_eq_left a]; omega
    · unfold fuel4; rw [ite_eq_right (by omega),ite_eq_right a]
      exact (reduction_rank (before := List.replicate 115 Checked.impossible)
        (List.length_replicate ..)).2.1 pc
  · unfold mask4
    refine ⟨by simp only [List.length_append,List.length_replicate,len],?_⟩
    intro pc
    by_cases h : pc < 39
    · right
      rw [List.getElem?_append_left (by simpa using h),List.getElem?_replicate,ite_eq_left h]
    · left
      rw [List.getElem?_append_right (by simp; omega),List.length_replicate]
      symm
      rw [List.getElem?_append_right (by omega),len]
  · exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,by simp,by simp⟩,⟨rfl,rfl,rfl⟩⟩

#print axioms seed_rank
end ExpLUT
