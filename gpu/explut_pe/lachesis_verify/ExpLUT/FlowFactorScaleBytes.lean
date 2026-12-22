import ExpLUT.FlowFactorIndex

/-! Verified footprint and clock for one family of dense factorization steps. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_row_bytes {f : Factor} {x : File} {w fuel b a : Nat}
    (hb : 100+b ≤ fuel)
    (span : Span f a 48 true) (base : x 1589 = a) (head : x 1590 = a+17)
    (next : f.cost 2251 x w b) : f.cost 2155 x w fuel := by
  unfold Factor.cost at *
  fcget span + 17
  fcget span + 0
  fcget span + 8
  fcget span + 16
  fcget span + 41
  fcget span + 24
  fcget span + 32
  fcget span + 40
  fcset span + 0
  fcset span + 8
  fcset span + 16
  fcset span + 24
  fcset span + 32
  fcset span + 40
  exact next.more (by fpay)

theorem factor_clear_bytes {f : Factor} {x : File} {w fuel b a : Nat}
    (hb : 7+b ≤ fuel)
    (span : Span f a 48 true) (base : x 1583 = a)
    (next : f.cost 2150 x w b) : f.cost 2143 x w fuel := by
  unfold Factor.cost at *
  fcset span + 0
  fcset span + 8
  fcset span + 16
  fcset span + 24
  fcset span + 32
  fcset span + 40
  exact next.more (by fpay)

theorem factor_diag_bytes {f : Factor} {x : File} {w fuel b a : Nat}
    (hb : 8+b ≤ fuel)
    (span : Span f a 48 true) (base : x 1456 = a)
    (next : f.cost 2130 x w b) : f.cost 2122 x w fuel := by
  unfold Factor.cost at *
  fcset span + 0
  fcset span + 8
  fcset span + 16
  fcset span + 24
  fcset span + 32
  fcset span + 40
  exact next.more (by fpay)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_row_bytes
#print axioms Flow.factor_clear_bytes
#print axioms Flow.factor_diag_bytes
end ExpLUT
