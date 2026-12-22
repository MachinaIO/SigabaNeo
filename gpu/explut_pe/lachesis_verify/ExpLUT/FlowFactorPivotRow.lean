import ExpLUT.FlowFactorTriangle

/-! Pivot column reads and dispatch to the triangular update loop. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_update_row (f : Factor) (x : File) (w i j b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (hj : j < frows f.wide) (ij : i < j)
    (pi : x 730 = i) (pj : x 1012 = j)
    (hb : 80000+b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → y 1012 = j → f.cost 1924 y w b) :
    f.cost 1387 x w fuel := by
  have h7 := h.handle
  have hg := h.start
  have idx := matrix_bounds hj hi
  have src := f.cell_span _ idx
  have room := src.bound
  have group := f.group_bound
  unfold Factor.cell fpos at room
  unfold fpos at idx
  have upper := f.maximum
  unfold Factor.cost
  fcput (i + f.slot * fsquare f.wide)
  · fcindex
  fcput (j * frows f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide + fpos f.wide j i)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + fpos f.wide j i))
  · fcindex
  fcput (f.base + 48*(f.slot * fsquare f.wide + fpos f.wide j i))
  · fcindex
  fcput (f.cell (fpos f.wide j i) + 17)
  · fcindex
  fcpeek src + 17
  fcpeek src + 0
  fcpeek src + 8
  fcpeek src + 16
  fcpeek src + 41
  fcpeek src + 24
  fcpeek src + 32
  fcput (i+1)
  · fcindex
  fcpeek src + 40
  fcput 0
  · simp [value,put,pj,AluOp.apply,Cmp.on,Cmp.test]; omega
  fcno
  fcput (i+1)
  · fcindex
  refine factor_triangle f _ w i j (i+1) (j-(i+1)) b _ ?_ hi hj ?_ ?_ ?_ (by omega)
    (by fcbudget) tail
  · fcfixed h
  · simpa [put] using pi
  · simpa [put] using pj
  · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_update_row
end ExpLUT
