import ExpLUT.FlowKeyRanges

/-! The validation of all consulted leaves, modular tables and Shoup pairs is stable under disjoint writes. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink InitPTX InitPTX.Verify InitPTX.Ring InitPTX.Ring.Fixtures

variable {u : Bool} {w z : Words} {l n : Nat}

/-- Static projection of the independent arithmetic tree onto the three
immutable input banks. The load size is the whole polynomial segment. -/
def KSupport (u : Bool) (l : Nat) : Nat → Expr → Prop
  | _,.zero => True
  | n,.load b a => b ≠ Bank.fourth ∧ a+128*n ≤ keySpan u b
  | n,.repack x | n,.aut _ x | n,.move _ _ x => KSupport u l n x
  | n,.add x y | n,.sub x y | n,.mul x y => KSupport u l n x ∧ KSupport u l n y
  | _,.digit _ x | _,.pad x => KSupport u l l x
  | _,.project d x => KSupport u l (2*l) x ∧
      ∀ t < 2*l, Ring.Layout.weight l d t+16 ≤ keySpan u .cfg

theorem Held.pair (h : Held u w z) {a v q : Nat} (ha : a+16 ≤ keySpan u .cfg)
    (pre : PairAt w a v q) : PairAt z a v q := by
  unfold PairAt
  rw [← h .cfg (by decide) a (by omega),← h .cfg (by decide) (a+8) (by omega)]
  exact pre

theorem Held.transfer (h : Held u w z) {x : Expr} {b : Basis}
    (bounds : KSupport u l n x) (pre : Fed b w l n x) : Fed b z l n x := by
  induction x generalizing n <;> rw [Fed] at pre ⊢ <;> rw [KSupport] at bounds
  case zero => trivial
  case load bank a =>
    intro t ht j hj
    have end' := bounds.2
    rw [← h bank bounds.1 _ (by unfold Ring.Layout.index; omega)]
    exact pre t ht j hj
  case repack _ ih | aut _ _ ih | move _ _ _ ih | digit _ _ ih | pad _ ih =>
    exact ih bounds pre
  case add _ _ ih jh | sub _ _ ih jh | mul _ _ ih jh =>
    exact ⟨ih bounds.1 pre.1,jh bounds.2 pre.2⟩
  case project _ _ ih =>
    exact ⟨ih bounds.1 pre.1,fun t ht => h.pair (bounds.2 t ht) (pre.2 t ht)⟩

theorem Held.encoding (h : Held u w z)
    (pre : InitPTX.Ring.Encoded (keyMode u).L w fixture) : InitPTX.Ring.Encoded (keyMode u).L z fixture := by
  refine ⟨pre.size,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [← h .cfg (by decide) _ ?_]
    · exact pre.modulus t ht
    · cases u <;> simp [Ring.Layout.modulus,keySpan,Context.span,Mode.L] at ht ⊢ <;> omega
  · intro t ht j hj
    apply h.pair _ (pre.psi t ht j hj)
    cases u <;> simp [Ring.Layout.psi,keySpan,Context.span,Mode.L] at ht ⊢ <;> omega
  · intro t ht
    apply h.pair _ (pre.invN t ht)
    cases u <;> simp [Ring.Layout.invN,keySpan,Context.span,Mode.L] at ht ⊢ <;> omega
  · intro d hd hlo t ht
    apply h.pair _ (pre.inv d hd hlo t ht)
    cases u <;> simp [Ring.Layout.inv,keySpan,Context.span,Mode.L] at hd ⊢ <;> omega
  · intro t ht
    dsimp only
    rw [← h .cfg (by decide) (Ring.Layout.rest _ _) ?_,
      ← h .cfg (by decide) (Ring.Layout.reciprocal _ _) ?_]
    · exact pre.recip t ht
    all_goals cases u <;> simp [Ring.Layout.rest,Ring.Layout.reciprocal,keySpan,
      Context.span,Mode.L] at ht ⊢ <;> omega

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Held.pair
#print axioms Flow.Held.transfer
#print axioms Flow.Held.encoding
end ExpLUT
