import ExpLUT.FlowRunner
import ExpLUT.ReplayBytes

/-! Availability and parameter freshness are stable across a checked lane. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096


open LachesisReplayLink

def available (init : Init) (m : Bytes) (x : Loc) := ∃ v, getByte init m x = some v

/-- Overwriting a byte may change its value but cannot invalidate an
existing initialized cell or overwrite a launch parameter. -/
structure Preserves (m n : Bytes) : Prop where
  fresh : Fresh m → Fresh n
  keeps : ∀ (init : Init) (x : Loc), available init m x → available init n x

variable {m n r : Bytes} {h : Heap} {d i : Nat} {allow : Nat → Nat → Bool}

theorem Preserves.same (m : Bytes) : Preserves m m := ⟨id,fun _ _ => id⟩

theorem Preserves.thenDo (a : Preserves m n) (b : Preserves n r) :
    Preserves m r :=
  ⟨fun x => b.fresh (a.fresh x),fun j x v => b.keeps j x (a.keeps j x v)⟩

theorem written_byte (init : Init) (m : Bytes) (l : Word) (v : Nat) (x : Loc)
    (hit : available init m x ∨ x ∈ l) : available init (writeLE m l v) x := by
  induction l generalizing m v with
  | nil => exact hit.resolve_right (by simp)
  | cons y ys ih =>
    rw [writeLE]
    apply ih
    by_cases hy : y = x
    · subst y
      exact Or.inl ⟨v%256,by simp [getByte]⟩
    · rcases hit with h|h
      · left
        simpa [available,getByte,Std.HashMap.getElem?_insert,hy] using h
      · exact Or.inr ((List.mem_cons.mp h).resolve_left (Ne.symm hy))

theorem preserves_write (m : Bytes) (l : Word) (v : Nat)
    (ok : ∀ x ∈ l, Dense.checkByte h d i allow x) : Preserves m (writeLE m l v) := by
  refine ⟨?_,fun init x haveX => written_byte _ _ _ _ _ (Or.inl haveX)⟩
  induction l generalizing m v with
  | nil => exact id
  | cons y ys ih =>
    intro fm
    rw [writeLE]
    apply ih _ _ (fun x hx => ok x (List.mem_cons_of_mem y hx))
    intro a j
    have hy : y ≠ Loc.byte a none j := by
      intro eq
      have bad := ok y List.mem_cons_self
      simp [eq,Dense.checkByte,privatePlace] at bad
    simpa only [Std.HashMap.getElem?_insert,beq_iff_eq,hy,ite_false] using fm a j

theorem preserves_event {init : Init} {ev : Ev Loc} {read : Nat → Nat → Bool}
    (pass : Dense.checkEvent h d i allow read ev)
    (step : event init m ev = some n) : Preserves m n := by
  unfold Dense.checkEvent at pass
  split at pass
  · cases step
    exact Preserves.same _
  · simp only [event,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,eq⟩ := step
    cases eq
    exact Preserves.same _
  · cases step
    exact preserves_write _ _ _ (List.all_eq_true.mp pass)
  · contradiction

theorem preserves_log {init : Init} {x : StepOut Loc} {read : Nat → Nat → Bool}
    (pass : Accepts (Dense.checkEvent h d i allow read) x)
    (run : publish init m x = some n) : Preserves m n := by
  unfold publish at run
  split at run
  · unfold Accepts at pass
    revert pass
    generalize x.own.flatten = ls at *
    induction ls generalizing m with
    | nil =>
      cases run
      exact fun _ => Preserves.same _
    | cons y ys ih =>
      intro all
      obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp all
      rw [List.foldlM_cons] at run
      cases e : event init m y with
      | none => simp [e] at run
      | some u =>
        rw [e] at run
        exact (preserves_event ok e).thenDo (ih run tail)
  · contradiction

theorem preserves_drive {init : Init} {read : Nat → Nat → Bool} {e : E}
    {fuel : Nat} {f : Replay.Frame} {res : Replay.Result}
    (pass : Checked.drive (Dense.checkEvent h d i allow read) e init e.code.toArray
      fuel f m = some res) : Preserves m res.bytes := by
  induction fuel generalizing f m with
  | zero => contradiction
  | succ fuel ih =>
    rw [Checked.drive] at pass
    split at pass
    · contradiction
    · split at pass
      · contradiction
      next q _ =>
        split at pass
        next approved =>
          split at pass
          · contradiction
          next n pub =>
            have grow := preserves_log approved pub
            split at pass
            · cases pass; exact grow
            · exact grow.thenDo (ih pass)
        · contradiction

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Preserves.same
#print axioms Flow.Preserves.thenDo
#print axioms Flow.written_byte
#print axioms Flow.preserves_write
#print axioms Flow.preserves_event
#print axioms Flow.preserves_log
#print axioms Flow.preserves_drive
end ExpLUT
