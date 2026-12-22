import ExpLUT.FlowKeySupport

/-! Bounds on all load leaves of the independent four-target KeyGen formula. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink InitPTX InitPTX.Verify InitPTX.Ring InitPTX.Ring.Fixtures

variable {u : Bool} {l n : Nat}

theorem KSupport.fold {f : Expr → Nat → Expr} {k : Nat} {z : Expr}
    (hz : KSupport u l n z)
    (step : ∀ j < k, ∀ x, KSupport u l n x → KSupport u l n (f x j)) :
    KSupport u l n ((List.range k).foldl f z) := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [List.range_succ,List.foldl_append]
    exact step k (by omega) _ (ih fun j hj => step j (by omega))

theorem KSupport.key (b : Bool) {i s : Nat} (hi : i < 4) (hs : s = 1 ∨ s = 2) :
    let a := keyMode b
    KSupport b a.L a.L (Formula.keygen a.L (a.rows+3*a.L) i s) := by
  intro a
  unfold Formula.keygen
  dsimp only
  rw [KSupport,KSupport]
  refine ⟨fold (fold ?_ ?_) ?_,?_⟩
  · split
    · apply fold
      · rw [KSupport]
        unfold Formula.pk
        rw [KSupport]
        refine ⟨by decide,?_⟩
        cases b <;> simp [a,keySpan,Context.span,Mode.L,Mode.rows,Ring.Layout.poly]
      intro j hj z prev
      rw [KSupport,KSupport]
      refine ⟨prev,?_⟩
      unfold Formula.key
      simp only [KSupport]
      refine ⟨⟨by decide,?_⟩,⟨by decide,?_⟩⟩ <;>
        cases b <;> simp [a,keySpan,Context.span,Mode.L,Mode.rows,Ring.Layout.poly] at hj ⊢ <;> omega
    · exact True.intro
  · intro h hh z prev
    apply fold prev
    intro j hj x hx
    have common : KSupport b a.L a.L
        (.sub x (.mul (.aut (Formula.group i)
          (Formula.pk a.L (2*(a.rows+3*a.L)+2+2*(h+1)*(2*(3*a.L))+j)))
          (Formula.key a.L (36*(2*(3*a.L))+4*(a.rows+3*a.L)+4*(3*a.L)+4+
            (3*i+h)*(2*(3*a.L))+j)))) := by
      unfold Formula.pk Formula.key
      rw [KSupport,KSupport,KSupport,KSupport,KSupport]
      refine ⟨hx,⟨by decide,?_⟩,⟨by decide,?_⟩⟩ <;>
        cases b <;> simp [a,keySpan,Context.span,Mode.L,Mode.rows,Ring.Layout.poly] at hj ⊢ <;> omega
    split
    next small =>
      unfold Formula.mac
      refine ⟨⟨⟨by decide,?_⟩,⟨by decide,?_⟩⟩,common⟩
      · cases b <;> simp [a,keySpan,Context.span,Mode.L,Ring.Layout.poly,
          Ring.Layout.gadget,Ring.Layout.p] at small ⊢ <;> omega
      · cases b <;> simp [a,keySpan,Context.span,Mode.L,Mode.rows,Ring.Layout.poly] at hj ⊢ <;> omega
    · exact common
  · intro d hd z prev
    unfold Formula.pk Formula.key
    rw [KSupport,KSupport,KSupport,KSupport,KSupport,KSupport]
    refine ⟨prev,⟨⟨by decide,?_⟩,?_⟩,⟨by decide,?_⟩⟩
    · cases b <;> simp [a,keySpan,Context.span,Mode.L,Mode.rows,Ring.Layout.poly]
    · intro t ht
      cases b <;> simp [a,keySpan,Context.span,Mode.L,Ring.Layout.weight] at hd ht ⊢ <;> omega
    · cases b <;> simp [a,keySpan,Context.span,Mode.L,Mode.rows,Ring.Layout.poly] at hd ⊢ <;> omega
  · unfold Formula.key
    rw [KSupport]
    refine ⟨by decide,?_⟩
    cases b <;> simp [a,keySpan,Context.span,Mode.L,Mode.rows,Ring.Layout.poly] <;> omega

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.KSupport.fold
#print axioms Flow.KSupport.key
end ExpLUT
