import ExpLUT.ReduceCode

/-! A static potential distributes the cost of the four nested backward edges across load and store instructions. -/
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

theorem reduction_rank {before : Code} (len : before.length = 115) :
    Checked.ranked rank4 reductionMask = true ∧
    (∀ pc, rank4 (pc+1) < rank4 pc + 181) ∧ rank4 115 ≤ 5000 ∧
    Checked.Mask (before ++ reduction) reductionMask ∧ Projection.Targets reductionMask := by
  refine ⟨?_,?_,by decide,?_,?_⟩
  · decide +kernel
  · intro pc
    by_cases small : pc < 3250
    · have all : ∀ pc : Fin 3250, rank4 (pc.val+1) < rank4 pc.val + 181 := by decide +kernel
      exact all ⟨pc,small⟩
    have tail (z : Nat) (hz : 3250 ≤ z) : rank4 z = 9347-z := by
      unfold rank4
      rw [min_eq_right (show 1 ≤ z-138 by omega),
        min_eq_right (show 4 ≤ z-157 by omega),
        min_eq_right (show 10 ≤ z-714 by omega),
        min_eq_right (show 1 ≤ z-972 by omega),
        min_eq_right (show 5 ≤ z-979 by omega),
        min_eq_right (show 1 ≤ z-3234 by omega),
        min_eq_right (show 5 ≤ z-3243 by omega)]
    rw [tail (pc+1) (by omega),tail pc (by omega)]; omega
  · unfold reductionMask
    refine ⟨by simp only [List.length_append,List.length_replicate,len],?_⟩
    intro pc
    by_cases h : pc < 115
    · right
      rw [List.getElem?_append_left (by simpa using h),List.getElem?_replicate,ite_eq_left h]
    · left
      rw [List.getElem?_append_right (by simp; omega),List.length_replicate]
      symm
      rw [List.getElem?_append_right (by omega),len]
  · exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,by simp,by simp⟩,⟨rfl,rfl,rfl⟩⟩

#print axioms reduction_rank
end ExpLUT
