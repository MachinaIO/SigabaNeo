import ExpLUT.FlowFactorWide

/-! Finite frequency traversal and publication of one transformed trapdoor entry. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_transform (f : Factor) (x : File) (i j steps b fuel : Nat)
    (h : TopVars f x) (pi : x 24 = i) (pj : x 16 = j)
    (cnt : i+1+steps = 16)
    (hb : steps*220+220+b ≤ fuel)
    (tail : ∀ y, TopVars f y → y 16 = j → f.cost 360 y 384 b) :
    f.cost 147 x 384 fuel := by
  induction steps generalizing x i fuel with
  | zero =>
    refine factor_frequency f x i j (10+b) _ h (by omega) pi pj (by omega) ?_
    intro y hy yi yj
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    apply Safe.more (b:=b)
    · apply tail
      · fctop hy
      · simpa [put] using yj
    · fcbudget
  | succ r ih =>
    rw [Nat.add_mul,one_mul] at hb
    refine factor_frequency f x i j (r*220+230+b) _ h (by omega) pi pj (by omega) ?_
    intro y hy yi yj
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput 1
    · finfer
    fcyes
    refine ih _ (i+1) _ ?_ ?_ ?_ (by omega) (by fcbudget)
    · fctop hy
    · simp [put]
    · simpa [put] using yj

theorem factor_transformed (f : Factor) (x : File) (j b fuel : Nat)
    (h : TopVars f x) (hj : j < frect f.wide) (pj : x 16 = j)
    (hb : 20+b ≤ fuel)
    (tail : ∀ y, TopVars f y → y 16 = j → f.cost 374 y 384 b) :
    f.cost 360 x 384 fuel := by
  have h7 := h.handle
  have offset := h.offset
  have dest := f.trap_span _ hj
  have room := dest.bound
  have group := f.traps_bound
  unfold Factor.trap at room
  unfold Factor.cost
  fcput (f.slot * frect f.wide + j)
  · fcindex
  fcput (48*(f.slot * frect f.wide + j))
  · simp only [List.map,value,put,ite_true]
    exact factor_mul_wide _ 48 (by omega) (by decide)
  fcput (f.base + 48*(f.slot * frect f.wide + j))
  · fcindex
  fcpoke dest + 0
  fcpoke dest + 8
  fcpoke dest + 16
  fcpoke dest + 24
  fcpoke dest + 32
  fcpoke dest + 40
  apply Safe.more (b:=b)
  · apply tail
    · fctop h
    · simpa [put] using pj
  · fcbudget

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_transform
#print axioms Flow.factor_transformed
end ExpLUT
