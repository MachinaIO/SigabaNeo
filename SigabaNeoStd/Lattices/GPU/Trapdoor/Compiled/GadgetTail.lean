import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRetrySites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetContext

/-!
# The end of a ballot of `gadget_kernel` on the round contexts

`GadgetRetrySites` runs the branches after a ballot on an arbitrary register
frame. This file states them on the contexts of `GadgetContext`, for the
machine of the kernel.

* `first t v old j c b` and `second t i x old j c b` are the registers at
  instructions 2486 and 4950: the broadcast bit `b`, the cursor `c` after the
  tie words and the winning integer `j`, in front of the context of the
  round that started at the cursor `old`.
* `lift` and `digit` run a ballot with an active lane. An accepted draw ends
  on `Context.lifted` at instruction 2494 or on `Context.accepted` at
  instruction 4961. A rejected draw ends as `liftNext` or `digitNext` say.
* `empty₁` and `empty₂` run a ballot without an active lane from
  instructions 2489 and 4955. The cursor advances by eight.
* `liftNext t v c z` holds when the lane `z` starts the next lift ballot at
  instruction 225 with the cursor `c`, or, when `c` is not below 896, leaves
  through instruction 5019 with the failure flag set. `digitNext t i x c z`
  is the same for a digit, with instruction 2679 and the exit at instruction
  4961 on `Context.missing`.

Every lane reads and writes no memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tail
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (Params Id machine)
open LiftFix (lo)
open Read (attempts)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread}
  {i c old : ℕ} {x j : ℤ} {v : ZMod 2013265921} {b : Bool}

/-- Proves a `Live` statement whose lookups all reduce. -/
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

private theorem weaken {pc : ℕ} {ρ σ : SymRegs} (hs : Abs s pc ρ) (h : Live ρ σ) :
    Abs s pc σ :=
  hs.sub h.sub

/-! ## The registers at the two sites -/

/-- The registers at instruction 2486: the broadcast bit, the cursor after the
tie words and the winning integer above the context of the lift round. -/
def first (t : Id p) (v : ZMod 2013265921) (old : ℕ) (j : ℤ) (c : ℕ) (b : Bool) : SymRegs :=
  [(2241,u b.toNat),(193,u c),(360,u (lo j))] ++ Context.lift t v old

/-- The registers at instruction 4950: the broadcast bit, the cursor after the
tie words and the winning integer above the context of the digit round. -/
def second (t : Id p) (i : ℕ) (x : ℤ) (old : ℕ) (j : ℤ) (c : ℕ) (b : Bool) : SymRegs :=
  [(4451,u b.toNat),(193,u c),(2568,u (lo j))] ++ Context.digit t i x old

/-! ## The outcome of a rejected or empty ballot -/

/-- The lane starts the next lift ballot with the cursor `c`, or leaves with
the failure flag set when the tape is exhausted. -/
def liftNext (t : Id p) (v : ZMod 2013265921) (c : ℕ) (z : Thread) : Prop :=
  if c < attempts then Abs z 225 (Context.lift t v c) else Abs z 5019 (Context.complete t 0 1)

/-- The lane starts the next digit ballot with the cursor `c`, or continues
without a digit when the tape is exhausted. -/
def digitNext (t : Id p) (i : ℕ) (x : ℤ) (c : ℕ) (z : Thread) : Prop :=
  if c < attempts then Abs z 2679 (Context.digit t i x c) else Abs z 4961 (Context.missing t)

/-! ## The lift site -/

/-- Instructions 2486 to 2493 after a lift ballot with an active lane. -/
theorem lift (hc : c ≤ attempts) (hs : Abs s 2486 (first t v old j c b)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      (if b then Abs z 2494 (Context.lifted t v j c) else liftNext t v c z) := by
  cases b
  · obtain ⟨z,run,hz⟩ := Retry.liftRetry (R := R) (M := M) (N := N) (k := c) (Entry.code t)
      hs rfl rfl hc
    refine ⟨z,run,?_⟩
    simp only [Bool.false_eq_true,ite_false,liftNext]
    by_cases lt : c < attempts
    · rw [Retry.next_retry lt] at hz
      rw [ite_eq_left lt]
      exact weaken hz (by live)
    · rw [Retry.next_exhausted (Nat.not_lt.mp lt)] at hz
      rw [ite_eq_right lt]
      exact weaken hz (by live)
  · obtain ⟨z,run,hz⟩ := Retry.liftAccept (R := R) (M := M) (N := N) (Entry.code t) hs rfl
    exact ⟨z,run,by simpa using weaken hz (σ := Context.lifted t v j c) (by live)⟩

/-- Instructions 2489 to 2493 after a lift ballot without an active lane. -/
theorem empty₁ (hc : c < attempts) (hs : Abs s 2489 (Context.lift t v c)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ liftNext t v (c+8) z := by
  obtain ⟨z,run,hz⟩ := Retry.liftEmpty (R := R) (M := M) (N := N) (k := c) (Entry.code t)
    hs rfl hc
  refine ⟨z,run,?_⟩
  unfold liftNext
  by_cases lt : c+8 < attempts
  · rw [Retry.next_retry lt] at hz
    rw [ite_eq_left lt]
    exact weaken hz (by live)
  · rw [Retry.next_exhausted (Nat.not_lt.mp lt)] at hz
    rw [ite_eq_right lt]
    exact weaken hz (by live)

/-! ## The digit site -/

/-- Instructions 4950 to 4960 after a digit ballot with an active lane. -/
theorem digit (hc : c ≤ attempts) (hs : Abs s 4950 (second t i x old j c b)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      (if b then Abs z 4961 (Context.accepted t i x j c) else digitNext t i x c z) := by
  cases b
  · obtain ⟨z,run,hz⟩ := Retry.digitRetry (R := R) (M := M) (N := N) (k := c)
      (x := u (lo j)) (Entry.code t) hs rfl rfl rfl hc
    refine ⟨z,run,?_⟩
    simp only [Bool.false_eq_true,ite_false,digitNext]
    by_cases lt : c < attempts
    · rw [Retry.next_retry lt] at hz
      rw [ite_eq_left lt]
      exact weaken hz (by live)
    · rw [Retry.next_exhausted (Nat.not_lt.mp lt)] at hz
      rw [ite_eq_right lt]
      exact weaken hz (by live)
  · obtain ⟨z,run,hz⟩ := Retry.digitAccept (R := R) (M := M) (N := N) (x := u (lo j))
      (Entry.code t) hs rfl rfl
    exact ⟨z,run,by simpa using weaken hz (σ := Context.accepted t i x j c) (by live)⟩

/-- Instructions 4955 to 4960 after a digit ballot without an active lane. -/
theorem empty₂ (hc : c < attempts) (hs : Abs s 4955 (Context.digit t i x c)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ digitNext t i x (c+8) z := by
  obtain ⟨z,run,hz⟩ := Retry.digitEmpty (R := R) (M := M) (N := N) (k := c) (Entry.code t)
    hs rfl hc
  refine ⟨z,run,?_⟩
  unfold digitNext
  by_cases lt : c+8 < attempts
  · rw [Retry.next_retry lt] at hz
    rw [ite_eq_left lt]
    exact weaken hz (by live)
  · rw [Retry.next_exhausted (Nat.not_lt.mp lt)] at hz
    rw [ite_eq_right lt]
    exact weaken hz (by live)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tail
