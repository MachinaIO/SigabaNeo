import ExpLUT.FlowFactorScaleBytes

/-! Verified footprint and clock for one family of dense factorization steps. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

macro "fcindex" : tactic => `(tactic|
  (simp [value,put,AluOp.apply,Factor.cell,fpos, *] <;> omega))

macro "fcbudget" : tactic => `(tactic|
  (simp only [Nat.sub_sub,Nat.reduceAdd] <;> omega))

structure RowVars (f : Factor) (i j : Nat) (x : File) : Prop extends Fixed f x where
  pivot : x 1451 = i
  row : x 1576 = i * frows f.wide + f.slot * fsquare f.wide
  col : x 1577 = i + f.slot * fsquare f.wide
  index : x 1578 = j

theorem factor_scale_pair (f : Factor) (x : File) (w i j b fuel : Nat)
    (h : RowVars f i j x) (hi : i < frows f.wide) (hj : j < frows f.wide)
    (hb : 120+b ≤ fuel)
    (tail : ∀ y, RowVars f i j y → f.cost 2251 y w b) :
    f.cost 2138 x w fuel := by
  have h7 := h.handle
  have hr := h.row
  have hc := h.col
  have hx := h.index
  have l := matrix_bounds hi hj
  have r := matrix_bounds hj hi
  have left := f.cell_span _ l
  have right := f.cell_span _ r
  have leftRoom := left.bound
  have rightRoom := right.bound
  have group := f.group_bound
  unfold Factor.cell fpos at leftRoom rightRoom
  unfold fpos at l r
  unfold Factor.cost
  fcput (f.slot * fsquare f.wide + fpos f.wide i j)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + fpos f.wide i j))
  · fcindex
  fcput (f.base + flower f.wide)
  · fcindex
  fcput (f.cell (fpos f.wide i j))
  · fcindex
  refine factor_clear_bytes (b:=b+105) ?_ left ?_ ?_
  · fcbudget
  · simp [put]
  unfold Factor.cost
  fcput (j * frows f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide + fpos f.wide j i)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + fpos f.wide j i))
  · fcindex
  fcput (f.cell (fpos f.wide j i))
  · fcindex
  fcput (f.cell (fpos f.wide j i)+17)
  · fcindex
  refine factor_row_bytes (b:=b) ?_ right ?_ ?_ ?_
  · fcbudget
  · simp [put]
  · simp [put]
  · apply tail
    constructor
    · fcfixed h.toFixed
    · simpa [put] using h.pivot
    · simpa [put] using hr
    · simpa [put] using hc
    · simpa [put] using hx

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_scale_pair
end ExpLUT
