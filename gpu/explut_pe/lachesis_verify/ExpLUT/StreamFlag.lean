import ExpLUT.Replay

/-! The stream diagnostic sets a common 32-bit word by a GPU-scoped
exchange. Only failing lanes emit that event. The return register dies at
the next instruction. Model any serialization, retaining each old value. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay

def flagLocs (k p : Nat) : List Loc :=
  [.heap k p,.heap k (p+1),.heap k (p+2),.heap k (p+3)]

def flagRecord (k p old : Nat) : StepOut Loc :=
  ⟨[[.acc ⟨flagLocs k p,.rmw exchange (.atom (.exch 1) 4) (some .ret) (.num old)⟩]],[]⟩

/-- Exact failure tail, including the destination register's previous flag
value and the RMW record, even for the second and later writers. -/
theorem stream_exchange_exit (e : E) (s : S) (d k p addr old : Nat) (a : Src Reg)
    (pc : e.code[s.pc]? = some (none,
      .atom exchange (.sp .global) 4 .exch d a [.imm 1]))
    (exit : e.code[s.pc+1]? = some (none,.exit))
    (ha : s.val e a = some addr)
    (hb : e.bytes (.sp .global) 4 4 addr = some (flagLocs k p))
    (hf : s.fault = false) (ho : old < 2^32) :
    let t := (s.set d old).adv
    let u := { t with pc := e.code.length }
    Run e s [flagRecord k p old,done] u ∧
    Forced e s (flagRecord k p old) t True ∧ Forced e t done u False ∧
    u.regs d = some old ∧ u.fault = false := by
  change old < 4294967296 at ho
  let t := (s.set d old).adv
  have next : e.code[t.pc]? = some (none,.exit) := exit
  have ht : t.fault = false := hf
  have imm : s.val e (.imm 1) = some 1 := rfl
  refine ⟨⟨t,?_,_,?_,rfl⟩,?_,?_,by simp [TState.adv,TState.set],hf⟩
  · unfold Valid
    rw [pc]
    exact ⟨(.num old,old),by
      simp [step,hf,Guard.eval,Instr.step,ha,hb,imm,Loaded,AtomUpd.of,flagRecord,
        Nat.mod_eq_of_lt ho,t]⟩
  · unfold Valid
    rw [next]
    exact ⟨(),by simp [step,ht,Guard.eval,Instr.step,done,t]⟩
  · intro r u valid same
    have eq := same trivial
    refine ⟨eq,?_⟩
    unfold Valid at valid
    rw [pc,eq] at valid
    obtain ⟨⟨v,n⟩,h⟩ := valid
    by_cases hv : Loaded 4 v n
    · simp [step,hf,Guard.eval,Instr.step,ha,hb,imm,hv,AtomUpd.of,flagRecord] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [Loaded,Nat.mod_eq_of_lt ho] at hv
      rw [hv]
    · simp [step,hf,Guard.eval,Instr.step,ha,imm,hv] at h
  · intro r u valid _
    unfold Valid at valid
    rw [next] at valid
    obtain ⟨c,h⟩ := valid
    simp [step,hf,Guard.eval,Instr.step,TState.set,TState.adv] at h
    exact ⟨h.1.symm,by simpa [TState.set,TState.adv,hf] using h.2.symm⟩

private theorem flagSet (init : Loc → Val) (m : Bytes) (k p : Nat) :
    readLE init (writeLE m (flagLocs k p) 1) (flagLocs k p) = some 1 := by
  simp only [readLE,getByte,writeLE,flagLocs,Std.HashMap.getElem?_insert,beq_iff_eq,
    Loc.heap.injEq]
  simp

theorem stream_exchange_bytes (init : Loc → Val) (m : Bytes) (k p old : Nat)
    (before : readLE init m (flagLocs k p) = some old) :
    publish init m (flagRecord k p old) = some (writeLE m (flagLocs k p) 1) ∧
    readLE init (writeLE m (flagLocs k p) 1) (flagLocs k p) = some 1 := by
  refine ⟨?_,flagSet init m k p⟩
  have len : (flagLocs k p).length = 4 := rfl
  simp [publish,flagRecord,event,len,before,Upd.eval,AtomUpd.apply]

def flagRecords (k p : Nat) : Bool → List Bool → List (StepOut Loc)
  | _, [] => []
  | prev, false :: xs => flagRecords k p prev xs
  | prev, true :: xs => flagRecord k p prev.toNat :: flagRecords k p true xs

private theorem flag_fold (init : Loc → Val) (k p : Nat) (xs : List Bool)
    (m : Bytes) (prev : Bool)
    (before : readLE init m (flagLocs k p) = some prev.toNat) :
    ∃ n, (flagRecords k p prev xs).foldlM (publish init) m = some n ∧
      readLE init n (flagLocs k p) = some ((prev || xs.any id).toNat) := by
  induction xs generalizing m prev with
  | nil => exact ⟨m,rfl,by simpa using before⟩
  | cons x xs ih =>
    cases x
    · simpa [flagRecords] using ih m prev before
    · obtain ⟨published,after⟩ := stream_exchange_bytes init m k p _ before
      obtain ⟨n,fold,read⟩ := ih _ true after
      exact ⟨n,by simp [flagRecords,published,fold],by simpa using read⟩

/-- Projection onto the shared flag. Success contributes no flag access.
After a wait, every ordering of the same lane outcomes gives the same bit. -/
theorem stream_flag_order (init : Loc → Val) (k p : Nat) (xs order : List Bool)
    (m : Bytes) (before : readLE init m (flagLocs k p) = some 0)
    (perm : order.Perm xs) :
    ∃ n, (flagRecords k p false order).foldlM (publish init) m = some n ∧
      readLE init n (flagLocs k p) = some (xs.any id).toNat ∧
      (xs.any id = false → n = m) := by
  obtain ⟨n,fold,read⟩ := flag_fold init k p order m false before
  refine ⟨n,fold,by simpa [perm.any_eq] using read,?_⟩
  intro noneFailed
  have all : order.any id = false := perm.any_eq.trans noneFailed
  have empty : flagRecords k p false order = [] := by
    clear perm fold read
    induction order with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp [flagRecords] at all ⊢
      exact ih (by simpa using all)
  simpa [empty,eq_comm] using fold

#print axioms stream_exchange_exit
#print axioms stream_exchange_bytes
#print axioms stream_flag_order
end ExpLUT
