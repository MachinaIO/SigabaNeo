import ExpLUT.FlowFactorStack
import ExpLUT.FlowFactorWide

/-! Conversion of sixteen coefficient words to private signed values. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem Factor.extent (f : Factor) : 1 ≤ frect f.wide ∧ frect f.wide ≤ 2646 := by
  cases f.wide <;> decide

theorem factor_packing (f : Factor) (x : File) (w j b fuel : Nat)
    (h : TopVars f x) (hj : j < frect f.wide) (pj : x 16 = j)
    (hb : 150+b ≤ fuel)
    (tail : ∀ y, TopVars f y → y 24 = 0 → y 16 = j → f.cost 147 y 384 b) :
    f.cost 15 x w fuel := by
  have h7 := h.handle
  have limit := f.extent.2
  have src := f.input_span _ hj
  have room := src.bound
  unfold Factor.cost
  fcput (j*16)
  · simp [value,AluOp.apply,pj,Nat.shiftLeft_eq]; omega
  fcput (j*128)
  · simp only [List.map,value,put,ite_true]
    rw [factor_mul_wide _ _ (by omega) (by decide)]
    omega
  fcput (f.base + j*128)
  · fcindex
  fcpeek src + 0
  fcput 0
  · rfl
  refine factor_pack_0 (b:=30+(30+(40+b))) (by fcbudget) src ?_ ?_ ?_
  · simpa [put] using h.localBase
  · simp [put]; omega
  refine factor_pack_1 (b:=30+(40+b)) le_rfl src ?_ ?_ ?_
  · simpa [put] using h.localBase
  · simp [put]; omega
  refine factor_pack_2 (b:=40+b) le_rfl src ?_ ?_ ?_
  · simpa [put] using h.localBase
  · simp [put]; omega
  refine factor_pack_3 (b:=b) le_rfl src ?_ ?_ ?_
  · simpa [put] using h.localBase
  · simp [put]; omega
  apply tail
  · fctop h
  · simp [put]
  · simpa [put] using pj

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Factor.extent
#print axioms Flow.factor_packing
end ExpLUT
