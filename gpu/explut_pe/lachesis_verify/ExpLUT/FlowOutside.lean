import ExpLUT.FlowAvailability

/-! Frame theorem for every accepted byte trace, independent of the generated program. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {m n : Bytes} {h : Heap} {d i p j : Nat} {allow : Nat → Nat → Bool}

theorem outside_write (m : Bytes) (l : Word) (v : Nat)
    (ban : allow p j = false) (ok : ∀ x ∈ l, Dense.checkByte h d i allow x) :
    (writeLE m l v)[Loc.heap p j]? = m[Loc.heap p j]? := by
  induction l generalizing m v with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ .heap p j := by
      rintro rfl
      have := ok _ List.mem_cons_self
      simp [Dense.checkByte,ban] at this
      split at this <;> simp at this
    rw [writeLE,ih _ _ (fun _ h => ok _ (List.mem_cons_of_mem _ h))]
    simp [Std.HashMap.getElem?_insert,hx]

theorem outside_event {init : Init} {ev : Ev Loc} {read : Nat → Nat → Bool}
    (ban : allow p j = false)
    (pass : Dense.checkEvent h d i allow read ev)
    (step : event init m ev = some n) : n[Loc.heap p j]? = m[Loc.heap p j]? := by
  unfold Dense.checkEvent at pass
  split at pass
  · cases step
    rfl
  · simp only [event,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,eq⟩ := step
    cases eq
    rfl
  · cases step
    exact outside_write _ _ _ ban (List.all_eq_true.mp pass)
  · contradiction

theorem outside_log {init : Init} {x : StepOut Loc} {read : Nat → Nat → Bool}
    (ban : allow p j = false)
    (pass : Accepts (Dense.checkEvent h d i allow read) x)
    (run : publish init m x = some n) : n[Loc.heap p j]? = m[Loc.heap p j]? := by
  unfold publish at run
  split at run
  · unfold Accepts at pass
    revert pass
    generalize x.own.flatten = ls at *
    induction ls generalizing m with
    | nil =>
      cases run
      exact fun _ => rfl
    | cons y ys ih =>
      intro all
      obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp all
      rw [List.foldlM_cons] at run
      cases e : event init m y with
      | none => simp [e] at run
      | some u =>
        rw [e] at run
        exact (ih run tail).trans (outside_event ban ok e)
  · contradiction

theorem outside_drive {init : Init} {read : Nat → Nat → Bool} {e : E}
    {fuel : Nat} {f : Replay.Frame} {res : Replay.Result}
    (ban : allow p j = false)
    (pass : Checked.drive (Dense.checkEvent h d i allow read) e init e.code.toArray
      fuel f m = some res) : res.bytes[Loc.heap p j]? = m[Loc.heap p j]? := by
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
            have grow := outside_log ban approved pub
            split at pass
            · cases pass; exact grow
            · exact (ih pass).trans grow
        · contradiction

theorem outside_stored {a : Nat} (h : Heap) {m n : Bytes}
    (eq : ∀ p j, absAddr h p j = a → n[Loc.heap p j]? = m[Loc.heap p j]?) :
    stored h n a = stored h m a ∧ snapshot h n a = snapshot h m a := by
  have st : stored h n a = stored h m a := by
    unfold stored
    cases he : location h a with
    | none => rfl
    | some l =>
      obtain ⟨p,j,b,rfl,atp,_,addr⟩ := replay_location he
      exact eq _ _ (by simp [absAddr,atp,addr])
  exact ⟨st,by simp only [snapshot,st]⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.outside_write
#print axioms Flow.outside_event
#print axioms Flow.outside_log
#print axioms Flow.outside_drive
#print axioms Flow.outside_stored
end ExpLUT
