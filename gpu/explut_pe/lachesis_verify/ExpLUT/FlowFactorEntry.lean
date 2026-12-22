import ExpLUT.FlowFactorTransform
import ExpLUT.FlowFactorPacking

/-! Composition of the rectangular conversion and lower-triangle factorization. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_entry (f : Factor) (x : File) (w j b fuel : Nat)
    (h : TopVars f x) (hj : j < frect f.wide) (pj : x 16 = j)
    (hb : 3800+b ≤ fuel)
    (tail : ∀ y, TopVars f y → y 16 = j → f.cost 374 y 384 b) :
    f.cost 15 x w fuel := by
  refine factor_packing f x w j (3600+(20+b)) _ h hj pj (by omega) ?_
  intro y hy yi yj
  refine factor_transform f y 0 j 15 (20+b) _ hy yi yj rfl (by omega) ?_
  intro z hz zj
  exact factor_transformed f z j b _ hz hj zj le_rfl tail

private theorem entries_cost (k fuel : Nat) (h : 4000*(k+1)+2300004000 ≤ fuel) :
    3800+(10+(4000*k+2300004000)) ≤ fuel := by
  rw [Nat.mul_succ,Nat.add_assoc] at h
  rw [Nat.add_left_comm 10, Nat.add_left_comm 3800]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl (4000*k))
    (by decide : 3800+(10+2300004000) ≤ 4000+2300004000)) h

private theorem entry_next (f : Factor) (x : File) (j r b : Nat)
    (h : TopVars f x) (pj : x 16 = j) (cnt : j+1+(r+1) = frect f.wide)
    (next : ∀ y, TopVars f y → y 16 = j+1 → f.cost 15 y 384 b) :
    f.cost 374 x 384 (10+b) := by
  have size := f.extent.2
  unfold Factor.cost
  fcput (j+1)
  · fcindex
  fcput 1
  · finfer
  fcyes
  apply Safe.more (b:=b)
  · apply next
    · fctop h
    · simp [put]
  · fcbudget

theorem factor_entries (f : Factor) (x : File) (w j steps fuel : Nat)
    (h : TopVars f x) (pj : x 16 = j) (cnt : j+1+steps = frect f.wide)
    (hb : 4000*steps+2300004000 ≤ fuel) : f.cost 15 x w fuel := by
  have size := f.extent.2
  induction steps generalizing x w j fuel with
  | zero =>
    refine factor_entry f x w j 2300000100 _ h (by omega) pj ?_ ?_
    · exact Nat.le_trans (by decide : 3800+2300000100 ≤ 2300004000) hb
    intro y hy yj
    unfold Factor.cost
    fcput (j+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    refine factor_gram_launch f _ 384 _ ?_ (by fcbudget)
    fctop hy
  | succ r ih =>
    refine factor_entry f x w j _ _ h (by omega) pj (entries_cost r _ hb) ?_
    intro y hy yj
    refine entry_next f y j r _ hy yj cnt ?_
    intro z hz zj
    exact ih z 384 (j+1) _ hz zj (by omega) le_rfl

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_entry
#print axioms Flow.factor_entries
end ExpLUT
