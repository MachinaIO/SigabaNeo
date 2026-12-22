import ExpLUT.FlowFactorPublish
import ExpLUT.InitRingExact

/-! Disjoint storage suffices to preserve KeyGen inputs without equating the entire heaps. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink InitPTX InitPTX.Verify InitPTX.Ring InitPTX.Ring.Fixtures

variable {u : Bool} {p : Dense.Plan} {m v : Bytes} {steps : Nat}

/-- Sizes from the checked ABI, including both fixed slots of a one-step key.
The sampler is the fourth pointer and is treated as read/write. -/
def keySpan (u : Bool) (b : Bank) :=
  (Context.span ⟨keyMode u,0,false,false,false,1⟩ b)

def bankBase (p : Dense.Plan) (b : Bank) := b.base (Task.key.args p.toLayout)

def Away (u : Bool) (p : Dense.Plan) :=
  ∀ b, b ≠ Bank.fourth →
    bankBase p b + keySpan u b ≤ p.sample ∨ p.sample+fstatus u+16 ≤ bankBase p b

def KeyWords (p : Dense.Plan) (m : Bytes) :=
  fromBytes (Task.key.args p.toLayout) (snapshot p.heap m)

def Held (u : Bool) (w z : Words) :=
  ∀ b, b ≠ Bank.fourth → ∀ a, a+8 ≤ keySpan u b → w b a = z b a

theorem factor_bounds {i x : Nat}
    (h : Dense.ownsByte (factorOut u p.sample) 16 i x) :
    p.sample ≤ x ∧ x < p.sample+fstatus u+16 := by
  cases u <;> simp [Dense.ownsByte,factorOut,denseArray,ftraps,frect,flower,fsquare,
    fstatus] at h ⊢ <;> omega

theorem factor_keeps (away : Away u p) (pub : (factorInstance u p).Published m v) :
    Held u (KeyWords p m) (KeyWords p v) := by
  intro b hb a ha
  have ok (k : Nat) (hk : k < 8) :
      snapshot p.heap v (bankBase p b+a+k) = snapshot p.heap m (bankBase p b+a+k) := by
    apply (pub.outside _ ?_).2
    intro i _ hi
    have bound := factor_bounds (p:=p) (u:=u) hi
    have := away b hb
    omega
  change Replay.word _ (bankBase p b+a) = Replay.word _ (bankBase p b+a)
  unfold Replay.word
  have ht : ∀ k ∈ List.range 8, k < 8 := fun _ h => List.mem_range.mp h
  generalize List.range 8 = ks at ht ⊢
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldr_cons,List.foldr_cons,ok k (ht k List.mem_cons_self),
      ih (fun _ h => ht _ (List.mem_cons_of_mem _ h))]

theorem key_after (pub : (factorInstance u p).Published m v)
    (hold : Held u (KeyWords p m) (KeyWords p v))
    (initial : Input (keyMode u) p.toLayout steps m) :
    Input (keyMode u) p.toLayout steps v := by
  refine ⟨initial.steps_ok,initial.heaps,pub.fresh,initial.spaces,?_,?_,?_⟩
  · intro i hi b a _ valid read k hk
    exact pub.keeps _ (initial.initialized i hi b a valid read k hk)
  · intro a ha size
    have eq := hold .cfg (by decide) a (by
      cases u <;> simp [keySpan,Context.span,Mode.L] at size ⊢ <;> omega)
    change Replay.word _ (p.cfg+a) = Replay.word _ (p.cfg+a) at eq
    rw [← eq]
    exact initial.moduli a ha size
  · intro task
    have eq := hold .third (by decide) 0 (by cases u <;> decide)
    change Replay.word (snapshot p.heap m) p.key = Replay.word (snapshot p.heap v) p.key at eq
    rw [← eq]
    exact initial.programLength task

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_bounds
#print axioms Flow.factor_keeps
#print axioms Flow.key_after
end ExpLUT
