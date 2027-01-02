import SigabaNeoStd.Encode.Enum
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace SigabaNeo.Encode.Enum

/-- The standard order of a finite interface as a bounded index. -/
def positions (ι : Type) [Enum ι] [DecidableEq ι] : ι ≃ Fin (Enum.list (α := ι)).length where
  toFun i := ⟨index i,index_lt i⟩
  invFun i := (Enum.list (α := ι)).get i
  left_inv i := getElem_index i
  right_inv i := by
    apply Enum.nodup.get_inj_iff.mp
    exact getElem_index _

variable (ι : Type) [Enum ι] [DecidableEq ι] [Fintype ι]

theorem length_eq_card : (Enum.list (α := ι)).length = Fintype.card ι :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (positions ι).symm)

theorem all_elements : (Enum.list (α := ι)).toFinset = Finset.univ := by
  ext i
  simp [Enum.complete i]

end SigabaNeo.Encode.Enum
