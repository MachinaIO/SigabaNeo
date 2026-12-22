import ExpLUT.FlowFactorDivide

/-! One complex division, including both complete 192-bit loops and publication of all six output fields. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_store_quotient {f : Factor} {x : File} {w fuel b a : Nat}
    (hb : 30 + b ≤ fuel)
    (h : Fixed f x) (span : Span f a 48 true) (ptr : x 739 = a + 17)
    (tail : f.cost 960 x w b) : f.cost 1363 x w fuel := by
  unfold Factor.cost at *
  fcget span + 40
  fcset span + 0
  fcset span + 8
  fcset span + 16
  fcset span + 24
  fcset span + 32
  fcset span + 40
  fcsplit
  · exact tail.more (by fcbudget)
  · exact Factor.state_end _ _ h (by fcbudget)

theorem factor_quotient (f : Factor) (x : File) (w i j b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (hj : j < frows f.wide)
    (pi : x 730 = i) (pj : x 729 = j) (hb : 18320 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → y 729 = j → f.cost 960 y w b) :
    f.cost 964 x w fuel := by
  have h284 := h.start
  have h7 := h.handle
  have hm := matrix_bounds hj hi
  have group := f.group_bound
  have cell := f.cell_span _ hm
  have room := cell.bound
  unfold Factor.cell fpos at room
  unfold fpos at hm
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
  fcload
  · refine cell.read 17 ?_ (by decide) (by decide) (by decide)
    simp [Factor.cell,fpos,value,put,ofInt]
    omega
  fcput 191
  · rfl
  refine factor_real f _ w _ 47 (9175+b) _ cell (by simp [put]) (by decide) rfl (by fcbudget) ?_
  intro z hz
  have ptr : z 739 = f.cell (fpos f.wide j i)+17 := by rw [hz _ (by decide)]; simp [put]
  unfold Factor.cost
  fcget cell + 16
  fcget cell + 41
  fcput 191
  · rfl
  refine factor_imaginary f _ w _ 47 (30+b) _ cell (by simp [put,ptr]) (by decide) rfl
    (by fcbudget) ?_
  intro y hy
  have eq : ∀ d : Nat, d ≤ 730 → y d = x d := by
    intro d hd
    rw [hy d (by omega)]
    have ne : ∀ c : Nat, 730 < c → d ≠ c := by intros; omega
    simp only [put,ite_eq_right (ne 878 (by decide))]
    rw [hz d (by omega)]
    simp [put,ne 746 (by decide),ne 739 (by decide),ne 738 (by decide),ne 737 (by decide),
      ne 736 (by decide),ne 735 (by decide),ne 732 (by decide)]
  have hy' := h.keep (y:=y) fun d hd => eq d (Nat.le_trans hd (by decide))
  refine factor_store_quotient (b:=b) le_rfl hy' cell ?_ ?_
  · rw [hy _ (by decide)]; simp [put,ptr]
  · exact tail y hy' ((eq _ (by decide)).trans pi) ((eq _ (by decide)).trans pj)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_store_quotient
#print axioms Flow.factor_quotient
end ExpLUT
