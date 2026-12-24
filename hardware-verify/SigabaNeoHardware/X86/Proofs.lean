import SigabaNeoHardware.X86
import SigabaNeoHardware.X86.ProcessProofs
import X86Proofs.Program.Execution

/-!
# Proving an ABI call by symbolic execution

A proof over the instruction library's abstract memory interface proves both
obligations. On the bare machine the finite trace supplies a successful run,
and the upstream determinism theorem supplies minimum fuel and uniqueness.
-/

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

namespace SigabaNeo.Hardware.X86

-- Bindings must stay universally quantified for each theorem.
set_option linter.concreteInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem addr_nat {a : ℕ} (ha : a < 2^64) : (addr a).toNat = a :=
  Nat.mod_eq_of_lt ha

theorem addr_add_nat {a i : ℕ} (ha : a + i < 2^64) :
    (addr a + addr i).toNat = a + i := by
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

open scoped X86.Machine.Hardware in
theorem Trace.returns [Bindings] {live : RamState → Prop} {boundary : ReturnBoundary}
    {s t : RamState} (h : Trace live boundary s t) :
    ∃ n, Returns boundary n s t := by
  induction h with
  | last _ step rip rsp => exact ⟨1, Returns.of_step step rip rsp⟩
  | more _ step next _ ih =>
    obtain ⟨n, hret⟩ := ih
    exact ⟨1 + n, (Advances.of_step step next).returns hret⟩

namespace Call

variable {ni no : ℕ} {c : Call ni no} {ret : Addr} {σ : Type} [PhysicalMemory σ]

theorem write_read {a : ℕ} (h : c.writable a) : c.readable a := Or.inl h

theorem exec_read {a : ℕ} (h : c.executable a) : c.readable a := Or.inr (Or.inl h)

theorem stack_slot (c : Call ni no) (i : ℕ) (hi : i < 8) :
    inRange (c.layout.stackBase + stackReserveBytes - 8 + i) c.layout.stackBase stackReserveBytes := by
  unfold inRange stackReserveBytes
  omega

section Machine

variable [Bindings] [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]

/-- Permission and frame facts available for a particular call. Every fact
holds for each memory satisfying the invariant, which ABI stores preserve: the
fixed process map, or presence of the ABI bytes on the additional bare machine. -/
structure Resources (c : Call ni no) (ret : Addr) (s : X86.State σ) (inv : σ → Prop) : Prop where
  ready : ReadyToStep s
  initial : inv s.external
  target : ret.toNat < memoryLimit σ
  low : ∀ a, a < 2^47 → c.readable a → a < memoryLimit σ
  present : ∀ m, inv m → ∀ a : Addr, c.readable a.toNat → (PhysicalMemory.read m a).isSome
  exec : ∀ m a v, inv m → c.executable a.toNat → PhysicalMemory.read m a = some v →
    MemoryLayout.CodeByte m a v
  read : ∀ m a n, inv m → (∀ i < n, c.readable (a + addr i).toNat) →
    DataModel.Accessible .Memory_Read m a n
  write : ∀ m a n, inv m → 0 < n → (∀ i < n, c.writable (a + addr i).toNat) →
    DataModel.Accessible .Memory_Write m a n ∧ DataModel.StoreSafe (σ := σ) a n
  keep : ∀ m a v, inv m → c.writable a.toNat → inv (PhysicalMemory.write m a v)
  same : ∀ m a v, inv m → c.writable a.toNat → PhysicalMemory.read (PhysicalMemory.write m a v) a = some v
  other : ∀ (m : σ) a v x, x ≠ a →
    PhysicalMemory.read (PhysicalMemory.write m a v) x = PhysicalMemory.read m x
  code_write : ∀ (m : σ) a v x w, x ≠ a → MemoryLayout.CodeByte m x w →
    MemoryLayout.CodeByte (PhysicalMemory.write m a v) x w

variable {s t : X86.State σ} {inv : σ → Prop}

theorem Resources.bound (r : Resources c ret s inv) {a n : ℕ} (pos : 0 < n)
    (hi : a + n ≤ 2^47) (ok : ∀ i < n, c.readable (a+i)) :
    a + n ≤ memoryLimit σ := by
  have := r.low (a + (n-1)) (by omega) (ok (n-1) (by omega))
  omega

/-- Readability of ABI bytes in any later state whose memory keeps the invariant. -/
theorem Resources.readableAt (r : Resources c ret s inv) (m : inv t.external) {a n : ℕ} (pos : 0 < n)
    (hi : a + n ≤ 2^47) (ok : ∀ i < n, c.readable (a+i)) :
    DataReadable t (addr a) n := by
  refine ⟨by rw [addr_nat (by omega)]; exact r.bound pos hi ok, r.read _ _ _ m ?_⟩
  intro i h
  rw [addr_add_nat (by omega)]
  exact ok i h

theorem Resources.writableAt (r : Resources c ret s inv) (m : inv t.external) {a n : ℕ} (pos : 0 < n)
    (hi : a + n ≤ 2^47) (ok : ∀ i < n, c.writable (a+i)) :
    DataWritable t (addr a) n := by
  have w := r.write _ (addr a) n m pos fun i h => by
    rw [addr_add_nat (by omega)]
    exact ok i h
  refine ⟨?_, w.1, w.2⟩
  rw [addr_nat (by omega)]
  exact r.bound pos hi (fun i hi => write_read (ok i hi))

theorem Resources.readable (r : Resources c ret s inv) {a n : ℕ} (pos : 0 < n)
    (hi : a + n ≤ 2^47) (ok : ∀ i < n, c.readable (a+i)) :
    DataReadable s (addr a) n := r.readableAt r.initial pos hi ok

theorem Resources.writable (r : Resources c ret s inv) {a n : ℕ} (pos : 0 < n)
    (hi : a + n ≤ 2^47) (ok : ∀ i < n, c.writable (a+i)) :
    DataWritable s (addr a) n := r.writableAt r.initial pos hi ok

theorem Resources.stackAt (r : Resources c ret s inv) (m : inv t.external)
    (hi : c.layout.stackBase + stackReserveBytes < 2^47) :
    DataReadable t c.sp 8 := by
  apply r.readableAt m (by decide) (by unfold stackReserveBytes at *; omega)
  exact fun i h => write_read (.inr (.inr (.inr (c.stack_slot i h))))

theorem Resources.stack (r : Resources c ret s inv)
    (hi : c.layout.stackBase + stackReserveBytes < 2^47) :
    DataReadable s c.sp 8 := r.stackAt r.initial hi

theorem Resources.text (r : Resources c ret s inv) (e : c.Entry ret s)
    (hi : c.textBase + c.program.text.size < 2^47) :
    BytesAt s (addr c.textBase) c.program.text.data.toList ∧
      c.textBase + c.program.text.size ≤ memoryLimit σ := by
  have hx : ∀ i < c.program.text.size, c.executable (c.textBase+i) := by
    intro i h
    change inRange (c.textBase + i) c.textBase c.program.text.size
    unfold inRange
    omega
  refine ⟨?_, r.bound (Nat.zero_lt_of_lt c.program.hEntryBound) (by omega)
    (fun i h => exec_read (hx i h))⟩
  intro i h
  have h' : i < c.program.text.size := by rw [Array.length_toList] at h; exact h
  apply r.exec _ _ _ r.initial
  · rw [addr_add_nat (by omega)]
    exact hx i h'
  · rw [Array.getElem_toList]
    exact e.text i h'

end Machine

private theorem guarded [Bindings] {s : X86.State Process} (m : c.Mapped s.external)
    (e : c.Entry ret s) : Resources c ret s c.Mapped where
  ready := ⟨CpuReady.of_prelude e.cpu, e.ready, e.features,
    Process.Controls.of_cpu e.cpu e.user e.smrr⟩
  initial := m
  target := e.caller
  low _ hi _ := hi
  present m hm a ha := (Process.read_present m a).mpr ((hm.read a).mpr ha)
  exec _ a _ hm hx read := ⟨read, Bool.and_eq_true _ _ |>.mpr
    ⟨(hm.read a).mpr (exec_read hx), (hm.execute a).mpr hx⟩⟩
  read _ _ _ hm ok := Process.allowed_iff.mpr fun i hi =>
    Bool.and_eq_true _ _ |>.mpr ⟨(hm.read _).mpr (ok i hi), rfl⟩
  write _ _ _ hm _ ok := ⟨Process.allowed_iff.mpr fun i hi =>
    Bool.and_eq_true _ _ |>.mpr ⟨(hm.read _).mpr (write_read (ok i hi)), (hm.write _).mpr (ok i hi)⟩,
    trivial⟩
  keep m a v hm hw := by
    refine ⟨hm.read, hm.write, hm.execute, ?_⟩
    change (m.badWrite || !(m.rights a).write) = false
    rw [hm.clean, (hm.write _).mpr hw]
    rfl
  same m a v hm hw := by
    change Process.read (Process.write m a v) a = some v
    simp [Process.read, Process.write, (hm.read a).mpr (write_read hw)]
  other m a v x h := Process.read_write_other m a x v h
  code_write m a v x _ h hx := ⟨(Process.read_write_other m a x v h).trans hx.1, hx.2⟩

/-- The bare-machine invariant: every ABI byte is present in RAM. -/
def Populated (c : Call ni no) (m : Ram) : Prop :=
  ∀ a : Addr, c.readable a.toNat → (PhysicalMemory.read m a).isSome

private theorem ram_read_insert (m : Ram) (a x : Addr) (v : UInt8) :
    PhysicalMemory.read (PhysicalMemory.write m a v) x = if a = x then some v else PhysicalMemory.read m x := by
  change (m.insert a v)[x]? = _
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases h : a = x <;> simp [h]
  rfl

open scoped X86.Machine.Hardware in
private theorem bare [b : Bindings] {s : RamState} (place : c.BareLayout ret)
    (idMap : Prelude.IdentityMappedMemory s) (wb : Prelude.WriteBackMemoryType b s 0)
    (e : c.Entry ret s) : Resources c ret s c.Populated where
  ready := ReadyToStep.ofRam e.cpu idMap e.ready e.smrr wb e.features
  initial := e.present
  target := place.1
  low a _ h := (place.2 a h).2
  present _ hm := hm
  exec _ _ _ _ _ h := h
  read _ _ _ hm ok i hi := hm _ (ok i hi)
  write m a n hm pos ok := by
    refine ⟨fun i hi => hm _ (write_read (ok i hi)), PageTableEntriesApart.of_frames (.inr ?_)⟩
    simpa [addr] using (place.2 _ (write_read (ok 0 pos))).1
  keep m a v hm _ x hx := by
    rw [ram_read_insert]
    split
    · rfl
    · exact hm x hx
  same m a v _ _ := by rw [ram_read_insert, if_pos rfl]
  other m a v x h := by rw [ram_read_insert, if_neg (Ne.symm h)]
  code_write m a v x w h hx := by
    change PhysicalMemory.read (PhysicalMemory.write m a v) x = some w
    rw [ram_read_insert, if_neg (Ne.symm h)]
    exact hx

theorem correct_of_trace {status : UInt32} {outputs : Fin no → ByteArray}
    (stack : c.layout.stackBase + stackReserveBytes < 2^47)
    (proof : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
      [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
      [MemoryModel σ] [DataModel σ] [StackModel σ]
      (ret : Addr) (s : X86.State σ) (inv : σ → Prop),
      c.Entry ret s → Resources c ret s inv →
      ∃ t, Trace c.Live (c.boundary ret) s t ∧ inv t.external ∧ c.Exit ret s t status outputs) :
    c.Correct status outputs := by
  intro b ret
  constructor
  · intro s map e
    exact proof ret s _ e (guarded map e)
  · intro place s idMap wb e
    let _ : Translate_Linear_To_Physical.Semantics Ram := Translate_Linear_To_Physical.defaultSemantics
    let _ : Handle_Vectored_Event.Semantics Ram := Handle_Vectored_Event.defaultSemantics
    have r := bare place idMap wb e
    obtain ⟨t, trace, _, post⟩ := proof ret s _ e r
    have hsp : stackPtr s = c.sp := e.rsp
    have hb : c.boundary ret = returnBoundary s := by
      change _ = ReturnBoundary.mk (memLoad s.external (stackPtr s) 64) (stackPtr s + 8)
      rw [hsp, e.slot]
      rfl
    rw [hb] at trace
    obtain ⟨_, run⟩ := trace.returns
    have slot : MemReadable s (stackPtr s) 8 := by
      rw [hsp]
      exact ⟨(r.stack stack).low, (r.stack stack).mem⟩
    obtain ⟨fuel, hu⟩ := Returns.unique r.ready.dataReady e.cpu.ss slot run
    exact ⟨fuel, t, hu, post⟩

end Call
end SigabaNeo.Hardware.X86
