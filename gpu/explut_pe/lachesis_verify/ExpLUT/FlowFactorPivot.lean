import ExpLUT.FlowFactorColumn
import ExpLUT.FlowFactorSchur

/-! Diagonal checks, error exits and reduction of the next column. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_pivot (f : Factor) (x : File) (w i b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (pos : x 725 = i)
    (hb : 2500000 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → f.cost 1382 y w b) :
    f.cost 1928 x w fuel := by
  have h7 := h.handle
  have hg := h.start
  have idx := diag_bounds hi
  have diag := f.cell_span _ idx
  have room := diag.bound
  have group := f.group_bound
  unfold Factor.cell at room
  unfold Factor.cost
  fcput (i)
  · fcindex
  fcput (i * fdiag f.wide)
  · fcindex
  fcput (i * fdiag f.wide + f.slot * fsquare f.wide)
  · fcindex
  fcput (48*(f.slot * fsquare f.wide + i * fdiag f.wide))
  · fcindex
  fcput (f.base + 48*(f.slot * fsquare f.wide + i * fdiag f.wide))
  · fcindex
  fcpeek diag + 0
  fcpeek diag + 8
  fcpeek diag + 16
  fcsplit
  · refine Factor.state_end _ _ ?_ (by fcbudget)
    fcfixed h
  refine Safe.go rfl (by fpay) ?_
  refine factor_reduce f _ w i b _ ?_ hi ?_ (by fcbudget) tail
  · fcfixed h
  · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_pivot
end ExpLUT
