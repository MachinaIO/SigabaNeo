import ExpLUT.FlowFactorGramSum

/-! Bounds on the scale reads and lower-matrix writeback in the Gram pass. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_gram_cell (f : Factor) (x : File) (w i j b fuel : Nat)
    (h : GramVars f x) (hi : i < frows f.wide) (hj : j < frows f.wide)
    (pi : x 286 = i) (pj : x 287 = j)
    (hb : 30 + b ≤ fuel)
    (tail : ∀ y, GramVars f y → y 286 = i → y 287 = j → f.cost 950 y w b) :
    f.cost 928 x w fuel := by
  have h7 := h.handle
  have hg := h.start
  have idx := matrix_bounds hi hj
  have dest := f.cell_span _ idx
  have room := dest.bound
  have group := f.group_bound
  unfold Factor.cell fpos at room
  unfold fpos at idx
  unfold Factor.cost
  fcput (i * frows f.wide)
  · fcindex
  fcput (i * frows f.wide + f.slot * fsquare f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide + fpos f.wide i j)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + fpos f.wide i j))
  · fcindex
  fcput (f.base + 48*(f.slot * fsquare f.wide + fpos f.wide i j))
  · fcindex
  fcpoke dest + 0
  fcpoke dest + 8
  fcpoke dest + 16
  fcpoke dest + 24
  fcpoke dest + 32
  fcpoke dest + 40
  apply Safe.more (b:=b)
  · apply tail
    · fcgram h
    · simpa [put] using pi
    · simpa [put] using pj
  · fcbudget

theorem factor_gram_scale (f : Factor) (x : File) (w b fuel : Nat)
    (h : GramVars f x)
    (hb : 125+b ≤ fuel)
    (tail : ∀ y, GramVars f y → y 286 = x 286 → y 287 = x 287 → f.cost 928 y w b) :
    f.cost 797 x w fuel := by
  have h7 := h.handle
  have scale := f.scale_span
  have bound := scale.bound
  have common : ∀ (y : File), y 604 = f.base + fscale f.wide → GramVars f y →
      y 286 = x 286 → y 287 = x 287 → f.cost 806 y w (110+b) := by
    intro y p hy yi yj
    unfold Factor.cost
    fcget scale + 40
    fcget scale + 24
    fcget scale + 32
    exact Safe.more (tail y hy yi yj) (by fcbudget)
  unfold Factor.cost
  fcput (f.base + fscale f.wide)
  · fcindex
  fcsplit
  · apply Safe.more (b:=110+b)
    · refine common _ ?_ ?_ ?_ ?_
      · simp [put]
      · fcgram h
      · simp [put]
      · simp [put]
    · fcbudget
  fcget scale + 0
  fcget scale + 8
  fcget scale + 16
  apply Safe.more (b:=110+b)
  · refine common _ ?_ ?_ ?_ ?_
    · simp [put]
    · fcgram h
    · simp [put]
    · simp [put]
  · fcbudget

theorem factor_gram_value (f : Factor) (x : File) (w i j b fuel : Nat)
    (h : GramVars f x) (hi : i < frows f.wide) (hj : j < frows f.wide)
    (pi : x 286 = i) (pj : x 287 = j)
    (hb : 9000 + b ≤ fuel)
    (tail : ∀ y, GramVars f y → y 286 = i → y 287 = j → f.cost 950 y w b) :
    f.cost 387 x w fuel := by
  have range := f.columns
  unfold Factor.cost
  fcput 0
  · rfl
  refine factor_gram_sum f _ w i j 0 (fcolumns f.wide-1) (125+(30+b)) _ ?_ hi hj ?_ ?_
    ?_ (by omega) (by fcbudget) ?_
  · fcgram h
  · simpa [put] using pi
  · simpa [put] using pj
  · simp [put]
  · intro y hy yi yj
    refine factor_gram_scale f y w (30+b) _ hy le_rfl ?_
    intro z hz zi zj
    exact factor_gram_cell f z w i j b _ hz hi hj (zi.trans yi) (zj.trans yj) le_rfl tail

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_gram_cell
#print axioms Flow.factor_gram_scale
#print axioms Flow.factor_gram_value
end ExpLUT
