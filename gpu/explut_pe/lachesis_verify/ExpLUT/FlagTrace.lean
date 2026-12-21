import ExpLUT.StreamFlag

/-! Full byte traces with arbitrary unrelated stores between exchanges. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay

/-- Ordinary records have no write overlapping the flag. This includes
local and vector stores. Reads cannot modify any byte. -/
inductive Ordinary (k p : Nat) : Ev Loc → Prop
  | read (ls n) : Ordinary k p (.acc ⟨ls,.read .weak .ret (.num n)⟩)
  | write (ls n) : (∀ x ∈ flagLocs k p, x ∉ ls) →
      Ordinary k p (.acc ⟨ls,.write .weak n⟩)
  | exit : Ordinary k p .exit

/-- The list of integers records the actual old values returned by exchanges.
No projection of the memory history is required. -/
inductive FlagTrace (k p : Nat) : List (StepOut Loc) → List Nat → Prop
  | nil : FlagTrace k p [] []
  | regular {r rs old} : (∀ ev ∈ (StepOut.own r).flatten, Ordinary k p ev) →
      FlagTrace k p rs old → FlagTrace k p (r :: rs) old
  | set {rs old x} : FlagTrace k p rs old →
      FlagTrace k p (flagRecord k p x :: rs) (x :: old)

private theorem writeLE_away (m : Bytes) (ls : List Loc) (n : Nat) (x : Loc)
    (away : x ∉ ls) : (writeLE m ls n)[x]? = m[x]? := by
  induction ls generalizing m n with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.mem_cons,not_or] at away
    rw [writeLE,ih _ _ away.2]
    simp [Std.HashMap.getElem?_insert,Ne.symm away.1]

private theorem frameOrdinary {init k p m n} {es : List (Ev Loc)}
    (plain : ∀ ev ∈ es, Ordinary k p ev)
    (ok : es.foldlM (event init) m = some n) (x : Loc) (hx : x ∈ flagLocs k p) :
    (n : Bytes)[x]? = (m : Bytes)[x]? := by
  induction es generalizing m with
  | nil => cases ok; rfl
  | cons e es ih =>
    rw [List.foldlM_cons] at ok
    have rest := fun ev h => plain ev (.tail e h)
    cases plain e (.head _) with
    | exit => exact ih rest ok
    | read ls v =>
      by_cases h : readLE init m ls = some v
      · apply ih rest
        simpa [event,h,guard] using ok
      · simp [event,h,guard] at ok
    | write ls v dis =>
      exact (ih (m := writeLE m ls v) rest ok).trans (writeLE_away _ _ _ x (dis _ hx))

private theorem preserveRead {m n : Bytes} {ls : List Loc} (init : Loc → Val)
    (same : ∀ x ∈ ls, n[x]? = m[x]?) : readLE init n ls = readLE init m ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [readLE,getByte,same x (.head _),ih (fun y h => same y (.tail x h))]

private theorem traceValues {k p m n rs old} (init : Loc → Val)
    (trace : FlagTrace k p rs old) (ran : rs.foldlM (publish init) m = some n)
    (prev : Nat) (start : readLE init m (flagLocs k p) = some prev) :
    old = [] ∧ (∀ x ∈ flagLocs k p, n[x]? = m[x]?) ∨
    (∃ tail, old = prev :: tail ∧ (∀ v ∈ tail, v = 1)) ∧
      readLE init n (flagLocs k p) = some 1 := by
  induction trace generalizing m prev with
  | nil => cases ran; exact .inl ⟨rfl,by simp⟩
  | @regular r rs old plain _ ih =>
    rw [List.foldlM_cons] at ran
    cases pub : publish init m r with
    | none => simp [pub] at ran
    | some u =>
      have frame : ∀ x ∈ flagLocs k p, u[x]? = m[x]? := by
        apply frameOrdinary (init := init) plain
        unfold publish at pub
        split at pub
        · exact pub
        · contradiction
      rw [pub] at ran
      rcases ih ran prev ((preserveRead init frame).trans start) with ⟨nil,same⟩|set
      · exact .inl ⟨nil,fun x hx => (same x hx).trans (frame x hx)⟩
      · exact .inr set
  | @set rs old x _ ih =>
    rw [List.foldlM_cons] at ran
    have eq : x = prev := by
      by_contra ne
      have len : (flagLocs k p).length = 4 := rfl
      simp [publish,flagRecord,event,len,start,Ne.symm ne,guard] at ran
    subst x
    obtain ⟨pub,read⟩ := stream_exchange_bytes init m k p prev start
    rw [pub] at ran
    right
    rcases ih ran 1 read with ⟨nil,same⟩|⟨⟨tail,ht,ones⟩,final⟩
    · exact ⟨⟨[],by rw [nil],by simp⟩,(preserveRead init same).trans read⟩
    · exact ⟨⟨old,rfl,by rw [ht]; simpa using ones⟩,final⟩

/-- For a complete replay history starting with a clear word, successful
lanes preserve its four bytes even if they write outputs. The first failure
returns zero, all subsequent failures return one, and the final value is one. -/
theorem stream_flag_trace {k p m n rs old} (init : Loc → Val)
    (trace : FlagTrace k p rs old) (ran : rs.foldlM (publish init) m = some n)
    (clear : readLE init m (flagLocs k p) = some 0) :
    (old = [] ∧ (∀ x ∈ flagLocs k p, n[x]? = m[x]?) ∧
        readLE init n (flagLocs k p) = some 0) ∨
    (∃ tail, old = 0 :: tail ∧ (∀ v ∈ tail, v = 1)) ∧
        readLE init n (flagLocs k p) = some 1 := by
  rcases traceValues init trace ran 0 clear with ⟨nil,same⟩|fail
  · exact .inl ⟨nil,same,(preserveRead init same).trans clear⟩
  · exact .inr fail

#print axioms stream_flag_trace
end ExpLUT
