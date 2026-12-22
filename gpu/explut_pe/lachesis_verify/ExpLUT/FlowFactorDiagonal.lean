import ExpLUT.FlowFactorRoot
import ExpLUT.FlowFactorRow

/-! The diagonal root and the subsequent scaling and clearing sweep, including early error exits. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_root_head (f : Factor) (x : File) (w i b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (reg : x 1451 = i)
    (hb : 7040 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 1451 = i → f.cost 2130 y w b) :
    f.cost 1952 x w fuel := by
  have hd := diag_bounds hi
  have cell := f.cell_span _ hd
  have room := cell.bound
  have h7 := h.handle
  have h284 := h.start
  have group := f.group_bound
  unfold Factor.cell at room
  unfold Factor.cost
  fcput (i * fdiag f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide + i * fdiag f.wide)
  · fcindex
  fcput (48 * (f.slot * fsquare f.wide + i * fdiag f.wide))
  · fcindex
  fcput (f.base + 48 * (f.slot * fsquare f.wide + i * fdiag f.wide))
  · fcindex
  fcput (f.cell (i * fdiag f.wide))
  · fcindex
  fcload
  · refine cell.read 0 ?_ (by decide) (by decide) (by decide)
    simp [Factor.cell,value,put,ofInt]; omega
  fcload
  · refine cell.read 8 ?_ (by decide) (by decide) (by decide)
    simp [Factor.cell,value,put,ofInt]; omega
  fcload
  · refine cell.read 16 ?_ (by decide) (by decide) (by decide)
    simp [Factor.cell,value,put,ofInt]; omega
  fcput 30
  · rfl
  refine factor_root f _ w 47 (b+8) _ (by decide) rfl ?_ ?_
  · fcbudget
  · intro y hy
    refine factor_diag_bytes (b:=b) (by omega) cell ?_ ?_
    · rw [hy 1456 (by decide)]
      simp [put]
    · apply tail
      · constructor
        · rw [hy 0 (by decide)]; simpa [put] using h.threads
        · rw [hy 1 (by decide)]; simpa [put] using h.group
        · rw [hy 2 (by decide)]; simpa [put] using h.lane
        · rw [hy 7 (by decide)]; simpa [put] using h.handle
        · rw [hy 284 (by decide)]; simpa [put] using h.start
      · rw [hy 1451 (by decide)]; simpa [put] using reg

theorem factor_sweep (f : Factor) (x : File) (w i b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (reg : x 1451 = i)
    (hb : 23400 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 1451 = i → f.cost 2253 y w b) :
    f.cost 1952 x w fuel := by
  refine factor_root_head f x w i (b+16360) _ h hi reg (by omega) ?_
  intro y hy hp
  have h284 := hy.start
  have mf := f.maximum
  have group := f.group_bound
  have hb := matrix_bounds hi hi
  unfold fpos at hb
  unfold Factor.cost
  fcput (i * frows f.wide)
  · fcindex
  fcput (i * frows f.wide + f.slot * fsquare f.wide)
  · fcindex
  fcput (i + f.slot * fsquare f.wide)
  · fcindex
  fcput i
  · fcindex
  refine factor_row f _ w i i (frows f.wide-(i+1)) b _ ?_ hi (by omega) ?_ tail
  · constructor
    · fcfixed hy
    · simpa [put] using hp
    · simp [put]
    · simp [put]
    · simp [put]
  · fcbudget

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_root_head
#print axioms Flow.factor_sweep
end ExpLUT
