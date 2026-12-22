import ExpLUT.FlowFactorScalePair

/-! The high, low and zero source windows of the unrolled 192-bit division loops. All possible reads are within the selected real or imaginary 24-byte field. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_window0 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 36+b ≤ fuel) (next : f.cost 1018 x w b) :
    f.cost 982 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 0
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 8
      exact next.more (by fcbudget)

theorem factor_window1 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 40+b ≤ fuel) (next : f.cost 1058 x w b) :
    f.cost 1018 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 0
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 8
      exact next.more (by fcbudget)

theorem factor_window2 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 36+b ≤ fuel) (next : f.cost 1094 x w b) :
    f.cost 1058 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 0
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 8
      exact next.more (by fcbudget)

theorem factor_window3 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 65+b ≤ fuel) (next : f.cost 1161 x w b) :
    f.cost 1096 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 0
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 8
      exact next.more (by fcbudget)

theorem factor_window4 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 36+b ≤ fuel) (next : f.cost 1216 x w b) :
    f.cost 1180 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 24
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 32
      exact next.more (by fcbudget)

theorem factor_window5 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 40+b ≤ fuel) (next : f.cost 1256 x w b) :
    f.cost 1216 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 24
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 32
      exact next.more (by fcbudget)

theorem factor_window6 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 36+b ≤ fuel) (next : f.cost 1292 x w b) :
    f.cost 1256 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 24
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 32
      exact next.more (by fcbudget)

theorem factor_window7 {f : Factor} {x : File} {a w b fuel : Nat}
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (hb : 65+b ≤ fuel) (next : f.cost 1359 x w b) :
    f.cost 1294 x w fuel := by
  unfold Factor.cost at *
  fcsplit
  · fcget span + 24
    exact next.more (by fcbudget)
  · fcsplit
    · exact next.more (by fcbudget)
    · fcget span + 32
      exact next.more (by fcbudget)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_window0
#print axioms Flow.factor_window1
#print axioms Flow.factor_window2
#print axioms Flow.factor_window3
#print axioms Flow.factor_window4
#print axioms Flow.factor_window5
#print axioms Flow.factor_window6
#print axioms Flow.factor_window7
end ExpLUT
