import ExpLUT.FlowFactorSubtract

/-! Diagonal cleanup and mirrored stores remain in the same warp slot. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

macro "fcpeek " h:term:max " + " off:term:max : tactic => `(tactic|
  (fcload
   · refine Span.read $h $off ?_ (by decide) (by decide) (by decide)
     simp [put, value, ofInt, Factor.cell, Factor.trap, fpos] <;> omega))

macro "fcpoke " h:term:max " + " off:term:max : tactic => `(tactic|
  (refine Safe.write rfl (Span.write $h $off ?_ (by decide) (by decide) (by decide)) (by fpay) ?_
   · simp [put, value, ofInt, Factor.cell, Factor.trap, fpos] <;> omega))

/-- Either clear the imaginary diagonal or fill the reflected cell. -/
theorem factor_reflect (f : Factor) (x : File) (w i j k a b fuel : Nat)
    (h : Fixed f x) (hj : j < frows f.wide) (hk : k < frows f.wide)
    (pi : x 730 = i) (pj : x 1012 = j) (pk : x 1097 = k)
    (span : Span f a 48 true) (ptr : x 1332 = a + 16)
    (hb : 30 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → y 1012 = j → y 1097 = k → f.cost 1921 y w b) :
    f.cost 1895 x w fuel := by
  unfold Factor.cost
  fcsplit
  · fcset span + 24
    fcset span + 32
    fcset span + 40
    exact Safe.more (tail x h pi pj pk) (by fcbudget)
  have h7 := h.handle
  have hg := h.start
  have idx := matrix_bounds hk hj
  have dest := f.cell_span _ idx
  have room := dest.bound
  have group := f.group_bound
  unfold Factor.cell fpos at room
  unfold fpos at idx
  fcput (k * frows f.wide)
  · fcindex
  fcput (j + f.slot * fsquare f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide + fpos f.wide k j)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + fpos f.wide k j))
  · fcindex
  fcput (f.base + 48*(f.slot * fsquare f.wide + fpos f.wide k j))
  · fcindex
  fcget span + 22
  fcget span + 20
  fcget span + 18
  fcpoke dest + 0
  fcpoke dest + 8
  fcpoke dest + 16
  fcpoke dest + 24
  fcpoke dest + 32
  fcpoke dest + 40
  apply Safe.more (b:=b)
  · apply tail
    · fcfixed h
    · simpa [put] using pi
    · simpa [put] using pj
    · simpa [put] using pk
  · fcbudget

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_reflect
end ExpLUT
