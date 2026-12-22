import ExpLUT.FlowFactorReflection

/-! Multiplication and subtraction in a single Schur update. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_schur (f : Factor) (x : File) (w i j k b fuel : Nat)
    (h : Fixed f x) (hj : j < frows f.wide) (hk : k < frows f.wide)
    (pi : x 730 = i) (pj : x 1012 = j) (pk : x 1097 = k)
    (hb : 200 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → y 1012 = j → y 1097 = k → f.cost 1921 y w b) :
    f.cost 1758 x w fuel := by
  have h7 := h.handle
  have hg := h.start
  have idx := matrix_bounds hj hk
  have dest := f.cell_span _ idx
  have room := dest.bound
  have group := f.group_bound
  unfold Factor.cell fpos at room
  unfold fpos at idx
  unfold Factor.cost
  fcput (j * frows f.wide)
  · fcindex
  fcput (j * frows f.wide + f.slot * fsquare f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide + fpos f.wide j k)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + fpos f.wide j k))
  · fcindex
  fcput (f.base + 48*(f.slot * fsquare f.wide + fpos f.wide j k))
  · fcindex
  fcput (f.cell (fpos f.wide j k) + 16)
  · fcindex
  fcpeek dest + 16
  fcpeek dest + 0
  refine factor_updated (b:=30+b) (by fcbudget) ?_ dest ?_ ?_
  · fcfixed h
  · simp [put]
  refine factor_reflect f _ w i j k _ b _ ?_ hj hk ?_ ?_ ?_ dest ?_ le_rfl tail
  · fcfixed h
  · simpa [put] using pi
  · simpa [put] using pj
  · simpa [put] using pk
  · simp [put]

theorem factor_product (f : Factor) (x : File) (w i j k b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (hj : j < frows f.wide) (hk : k < frows f.wide)
    (pi : x 730 = i) (pj : x 1012 = j) (pk : x 1097 = k)
    (hb : 500 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → y 1012 = j → y 1097 = k → f.cost 1921 y w b) :
    f.cost 1482 x w fuel := by
  have h7 := h.handle
  have hg := h.start
  have idx := matrix_bounds hk hi
  have src := f.cell_span _ idx
  have room := src.bound
  have group := f.group_bound
  unfold Factor.cell fpos at room
  unfold fpos at idx
  unfold Factor.cost
  fcput (i + f.slot * fsquare f.wide)
  · fcindex
  fcput (k * frows f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide + fpos f.wide k i)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + fpos f.wide k i))
  · fcindex
  fcput (f.base + 48*(f.slot * fsquare f.wide + fpos f.wide k i))
  · fcindex
  fcpeek src + 16
  fcpeek src + 40
  fcpeek src + 32
  fcpeek src + 24
  fcpeek src + 0
  fcpeek src + 8
  refine factor_schur f _ w i j k b _ ?_ hj hk ?_ ?_ ?_ (by fcbudget) tail
  · fcfixed h
  · simpa [put] using pi
  · simpa [put] using pj
  · simpa [put] using pk

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_schur
#print axioms Flow.factor_product
end ExpLUT
