import ExpLUT.FlowFactorIndex
import ExpLUT.FlowFactorScalePair

/-! Memory footprints of the two components of a complex subtraction. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_sub_real {f : Factor} {x : File} {w fuel b a : Nat}
    (hb : 60+b ≤ fuel) (span : Span f a 48 true)
    (ptr : x 1332 = a+16) (tail : f.cost 1823 x w b) :
    f.cost 1773 x w fuel := by
  unfold Factor.cost at *
  have join : f.cost 1803 x w (25+b) := by
    unfold Factor.cost
    fcsplit
    · fcget span + 8
      exact tail.more (by fcbudget)
    · fcget span + 8
      exact tail.more (by fcbudget)
  unfold Factor.cost at join
  fcsplit
  · fcget span + 8
    exact tail.more (by fcbudget)
  fcsplit
  · exact join.more (by fcbudget)
  fcsplit
  · exact join.more (by fcbudget)
  fcget span + 8
  exact join.more (by fcbudget)

theorem factor_sub_imag {f : Factor} {x : File} {w fuel b a : Nat}
    (hb : 60+b ≤ fuel) (span : Span f a 48 true)
    (ptr : x 1332 = a+16) (tail : f.cost 1879 x w b) :
    f.cost 1823 x w fuel := by
  unfold Factor.cost at *
  have join : f.cost 1857 x w (25+b) := by
    unfold Factor.cost
    fcsplit
    · fcget span + 32
      exact tail.more (by fcbudget)
    · fcget span + 32
      exact tail.more (by fcbudget)
  unfold Factor.cost at join
  fcget span + 40
  fcget span + 24
  fcsplit
  · fcget span + 32
    exact tail.more (by fcbudget)
  fcsplit
  · exact join.more (by fcbudget)
  fcsplit
  · exact join.more (by fcbudget)
  fcget span + 32
  exact join.more (by fcbudget)

theorem factor_updated {f : Factor} {x : File} {w fuel b a : Nat}
    (hb : 145+b ≤ fuel) (h : Fixed f x) (span : Span f a 48 true)
    (ptr : x 1332 = a+16) (tail : f.cost 1895 x w b) :
    f.cost 1773 x w fuel := by
  refine factor_sub_real (b:=60+(25+b)) (by omega) span ptr ?_
  refine factor_sub_imag (b:=25+b) le_rfl span ptr ?_
  unfold Factor.cost at *
  fcset span + 0
  fcset span + 8
  fcset span + 16
  fcset span + 24
  fcset span + 32
  fcset span + 40
  fcsplit
  · exact Factor.state_end _ _ h (by fcbudget)
  · exact tail.more (by fcbudget)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_sub_real
#print axioms Flow.factor_sub_imag
#print axioms Flow.factor_updated
end ExpLUT
