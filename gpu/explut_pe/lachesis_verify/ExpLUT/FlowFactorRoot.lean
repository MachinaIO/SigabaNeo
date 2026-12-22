import ExpLUT.FlowFactorClose

/-! Verified footprint and clock for one family of dense factorization steps. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem down_mod (v k : Nat) (hk : k < 48)
    (start : (v + 65) % 4294967296 = 2*(k+1)+1) :
    ((v + 4294967294) % 4294967296 + 65) % 4294967296 = 2*k+1 := by
  rw [Nat.mod_add_mod,show v+4294967294+65 = v+65+4294967294 by omega,← Nat.mod_add_mod,
    start, show 2*(k+1)+1+4294967294 = 2*k+1+4294967296 by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem root_credit {k b fuel : Nat} (credit : (k+1+1)*146+b ≤ fuel) :
    (k+1)*146+b ≤ fuel-141 := by
  rw [Nat.add_mul, one_mul] at credit
  generalize (k+1)*146 = z at credit ⊢
  omega

/-- The two-bit loop computes the 96-bit scaled root. The low counter
    wraps in 32 bits. Register 1466 holds the high bit of the current pair. -/
theorem factor_root (f : Factor) (x : File) (w k b fuel : Nat) (hk : k < 48)
    (start : (x 1461 + 65) % 4294967296 = 2*k+1)
    (credit : (k+1)*146 + b ≤ fuel)
    (tail : ∀ y : File, (∀ r, r < 1461 → y r = x r) → f.cost 2122 y w b) :
    f.cost 1965 x w fuel := by
  induction k generalizing x fuel with
  | zero =>
    unfold Factor.cost
    fcput 1
    · simpa [value,AluOp.apply] using start
    fcput 0
    · finfer
    fcput ((x 1461+4294967294)%4294967296)
    · simp [value,put,AluOp.apply]
    fcput 0
    · finfer
    fcno
    apply Safe.more (b := b)
    · apply tail
      intro r hr
      simp [put,hr.ne, (Nat.lt_of_lt_of_le hr (by decide : (1461 : Nat) ≤ 1466)).ne,
        (Nat.lt_of_lt_of_le hr (by decide : (1461 : Nat) ≤ 1518)).ne,
        (Nat.lt_of_lt_of_le hr (by decide : (1461 : Nat) ≤ 1567)).ne]
    · fpay
  | succ k ih =>
    unfold Factor.cost
    fcput (2*(k+1)+1)
    · simpa [value,AluOp.apply] using start
    fcput (2*(k+1))
    · finfer
    fcput ((x 1461+4294967294)%4294967296)
    · simp [value,put,AluOp.apply]
    fcput 1
    · finfer
    fcyes
    have down := down_mod _ k (by omega) start
    refine ih _ _ (by omega) ?_ ?_ ?_
    · simpa [put] using down
    · clear start down tail ih
      simp only [Nat.sub_sub, Nat.reduceAdd]
      exact root_credit credit
    · intro y he
      apply tail
      intro r hr
      rw [he r hr]
      simp [put,hr.ne, (Nat.lt_of_lt_of_le hr (by decide : (1461 : Nat) ≤ 1466)).ne,
        (Nat.lt_of_lt_of_le hr (by decide : (1461 : Nat) ≤ 1518)).ne,
        (Nat.lt_of_lt_of_le hr (by decide : (1461 : Nat) ≤ 1567)).ne]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.down_mod
#print axioms Flow.factor_root
end ExpLUT
