import SigabaNeoHardware.X86.Proofs
import X86Proofs.Instructions.Call.Step
import X86Proofs.Instructions.Mov.Step

/-!
# Straight-line proofs for SysV leaf kernels

A cursor describes the remaining instruction bytes and a proof of the
executed prefix. Each advance needs an actual generated machine step.
-/

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Prelude.Execution.CallingConvention

namespace SigabaNeo.Hardware.X86.Call

set_option linter.concreteInstances false
set_option backward.isDefEq.lazyWhnfCore false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

variable {ni no : ℕ} {c : Call ni no} {ret : Addr} {σ : Type} [PhysicalMemory σ]
  [Bindings] [tr : Translate_Linear_To_Physical.Semantics σ]
  [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {initial s t : X86.State σ} {bytes : List UInt8}

/-- Register-like components a leaf proof may change before the return.
Memory effects are checked separately against the ABI map. -/
def volatile : Component → Bool
  | .rip | .flags | .mem .. => true
  | .reg r => [0,1,2,6,7,8,9,10,11].contains r
  | _ => false

structure Cursor (c : Call ni no) (ret : Addr) (initial s : X86.State σ)
    (bytes : List UInt8) : Prop where
  ready : ReadyToStep s
  code : BytesAt s s.RIP bytes
  low : s.RIP.toNat + bytes.length ≤ memoryLimit σ
  lower : c.textBase ≤ s.RIP.toNat
  upper : s.RIP.toNat + bytes.length ≤ c.textBase + c.program.text.size
  rest : c.program.text.data.toList.drop (s.RIP.toNat - c.textBase) = bytes
  stack : inRange c.sp.toNat c.layout.stackBase stackReserveBytes
  rsp : s.regValue .rsp = c.sp
  fixed : fixedPart s = fixedPart initial
  saved : ∀ k, volatile k = false → k.isMem = false → k.Agrees initial s
  chain : ∀ t, Trace c.Live (c.boundary ret) s t → Trace c.Live (c.boundary ret) initial t

/-- Stated for any address, so that checking it never unfolds the stack layout. -/
private theorem ne_add_eight (x : Addr) : x ≠ x + 8 := fun h => by
  have bad := congrArg BitVec.toNat h
  change x.toNat = (x.toNat + 8) % 2^64 at bad
  omega

namespace Cursor

theorem start [DataModel σ] {inv : σ → Prop}
    (e : c.Entry ret s) (r : Resources c ret s inv)
    (stack : c.layout.stackBase + stackReserveBytes < 2^47)
    (image : c.textBase + c.program.text.size < 2^47)
    (entry : c.program.entryOffset = 0) :
    Cursor c ret s s c.program.text.data.toList := by
  obtain ⟨code, low⟩ := r.text e image
  have ip : s.RIP = addr c.textBase := by rw [e.rip, entry, Nat.add_zero]
  have pc : s.RIP.toNat = c.textBase := by rw [ip, addr_nat (by omega)]
  have len : c.program.text.data.toList.length = c.program.text.size := Array.length_toList
  refine ⟨r.ready, ip.symm ▸ code, ?_, pc.ge, ?_, ?_, ?_, e.rsp, rfl,
    fun k _ _ => Component.Agrees.refl _ _, fun _ h => h⟩
  · rwa [pc, len]
  · rw [pc, len]
  · rw [pc, Nat.sub_self, List.drop_zero]
  · unfold sp
    rw [addr_nat (by omega)]
    have slot := c.stack_slot 0 (by decide)
    rwa [Nat.add_zero] at slot

theorem live (p : Cursor c ret initial s bytes) (e : c.Entry ret initial) (pos : 0 < bytes.length)
    (allowed : permitted bytes = true) :
    c.Live s := by
  have top := p.upper
  refine ⟨(congrArg (·.CPL) p.fixed).trans e.user, ⟨p.lower, ?_⟩,
    by rw [p.rest]; exact allowed, p.rsp.symm ▸ p.stack⟩
  change s.RIP.toNat < c.textBase + c.program.text.size
  omega

theorem advance (head tail : List UInt8) (e : c.Entry ret initial)
    (p : Cursor c ret initial s (head ++ tail)) (nonempty : 0 < head.length)
    (step : X86.Machine.step s tr ev = some (.next t))
    (ready : ReadyToStep t) (rip : t.RIP = BitVec.add s.RIP (addr head.length))
    {writes : List Component} (frame : AgreesExcept writes s t)
    (ok : writes.all volatile)
    (code : BytesAt t s.RIP (head ++ tail))
    (allowed : permitted (head ++ tail) = true := by rfl) : Cursor c ret initial t tail := by
  have keeps (k : Component) (hk : volatile k = false) (hm : k.isMem = false) :
      k.Agrees s t := frame.agree k (fun h => Bool.false_ne_true
        (hk.symm.trans (List.all_eq_true.mp ok k h))) hm
  have rsp : t.regValue .rsp = c.sp :=
    (show t.regValue .rsp = s.regValue .rsp from keeps (.reg 4) rfl rfl).trans p.rsp
  have low := p.low
  have top := p.upper
  have bottom := p.lower
  rw [List.length_append] at low top
  have room : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  have pc : t.RIP.toNat = s.RIP.toNat + head.length := by
    rw [rip]
    change ((show Addr from s.RIP) + addr head.length).toNat = _
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨ready, ?_, by omega, by omega, by omega, ?_, p.stack, rsp, frame.rest.trans p.fixed,
    fun k hk hm => (p.saved k hk hm).trans (keeps k hk hm), ?_⟩
  · rw [rip]
    exact code.append_right
  · rw [pc, Nat.sub_add_comm bottom, ← List.drop_drop, p.rest, List.drop_left]
  · intro final next
    apply p.chain
    refine .more (p.live e (by rw [List.length_append]; omega) allowed) step (Or.inr ?_) next
    rw [rsp]
    exact ne_add_eight c.sp

/-- Specialization to a step that leaves all memory unchanged. -/
theorem advanceReg (head tail : List UInt8) (e : c.Entry ret initial)
    (p : Cursor c ret initial s (head ++ tail)) (nonempty : 0 < head.length)
    (step : X86.Machine.step s tr ev = some (.next t))
    (ready : ReadyToStep t) (rip : t.RIP = BitVec.add s.RIP (addr head.length))
    {writes : List Component} (frame : AgreesExcept writes s t)
    (ok : writes.all volatile) (mem : t.external = s.external)
    (allowed : permitted (head ++ tail) = true := by rfl) : Cursor c ret initial t tail :=
  p.advance head tail e nonempty step ready rip frame ok (p.code.of_external_eq mem.symm) allowed

theorem prefixBound (head tail : List UInt8) (p : Cursor c ret initial s (head ++ tail)) :
    s.RIP.toNat + head.length ≤ memoryLimit σ := by
  have := p.low
  rw [List.length_append] at this
  omega

theorem prefixCode (head tail : List UInt8) (p : Cursor c ret initial s (head ++ tail)) :
    BytesAt s s.RIP head := p.code.append_left

variable [DataModel σ] [StackModel σ]

/-- Finish a leaf at a plain near return. The ABI frame is derived from
the register effects of the preceding instructions and that of RET. -/
theorem finish (e : c.Entry ret initial) (p : Cursor c ret initial s [0xc3])
    (slot : memLoad s.external c.sp 64 = ret) (read : DataReadable s c.sp 8)
    (low : ret.toNat < memoryLimit σ) (rax : s.regValue .rax = 0) :
    ∃ t, Trace c.Live (c.boundary ret) initial t ∧ t.external = s.external ∧
      SysVCalleeReturn initial t ret ∧ t.CPL = 3 ∧ t.regValue .rax = 0 := by
  have spEq : stackPtr s = c.sp := p.rsp
  have target : stackTop s = ret := by
    change memLoad s.external (stackPtr s) 64 = _
    rw [spEq, slot]
  let next := BitVec.add s.RIP 1#64
  let u := afterStep s 1 fun t => retState (withNextIP t next)
  have step : X86.Machine.step s tr ev = some (.next u) :=
    ret_step s p.ready p.code p.low (spEq.symm ▸ read) (target.symm ▸ low)
  have ip : u.RIP = ret := (afterStep_ret_rip 1 next).trans target
  have rsp : u.regValue .rsp = c.sp + 8 :=
    (Operand.read_afterStep_ret_rsp s 1 next).trans (congrArg (· + 8) spEq)
  have frame := AgreesExcept.afterStep_ret s 1 next
  have saved (k : Component) (notCaller : volatile k = false) (notStack : k ≠ .reg 4)
      (reg : k.isMem = false) : k.Agrees initial u := by
    apply (p.saved k notCaller reg).trans
    apply frame.agree k _ reg
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | rfl)
    · exact notStack h
    · contradiction
  have fixed : fixedPart u = fixedPart initial := frame.rest.trans p.fixed
  have df : dfBit u.RFLAGS = dfBit initial.RFLAGS := saved .df rfl (by decide) rfl
  have mx : u.MXCSR = initial.MXCSR := saved .mxcsr rfl (by decide) rfl
  have tags : u.FP87_Tag_Word = initial.FP87_Tag_Word := saved .ftw rfl (by decide) rfl
  refine ⟨u, p.chain u (.last (p.live e (by decide) rfl) step ip rsp), rfl, ?_,
    (congrArg (·.CPL) fixed).trans e.user,
    (show u.regValue .rax = s.regValue .rax from frame.agree (.reg 0) (by decide) rfl).trans rax⟩
  exact ⟨ip, by rw [e.rsp]; exact rsp, saved (.reg 3) rfl (by decide) rfl,
    saved (.reg 5) rfl (by decide) rfl, saved (.reg 12) rfl (by decide) rfl,
    saved (.reg 13) rfl (by decide) rfl, saved (.reg 14) rfl (by decide) rfl,
    saved (.reg 15) rfl (by decide) rfl, ⟨df.trans e.df.df⟩, congrArg mxcsrControlBits mx,
    saved .fcw rfl (by decide) rfl, fun h => tags.trans h, congrArg (·.FS) fixed⟩

/-- Common success epilogue, MOV EAX, 0 followed by RET. -/
theorem zeroReturn (e : c.Entry ret initial)
    (p : Cursor c ret initial s [0xb8,0,0,0,0,0xc3])
    (slot : memLoad s.external c.sp 64 = ret) (read : DataReadable s c.sp 8)
    (low : ret.toNat < memoryLimit σ) :
    ∃ t, Trace c.Live (c.boundary ret) initial t ∧ t.external = s.external ∧
      SysVCalleeReturn initial t ret ∧ t.CPL = 3 ∧ t.regValue .rax = 0 := by
  let head : List UInt8 := [0xb8,0,0,0,0]
  let next := BitVec.add s.RIP 5#64
  let u := afterStep s 5 fun t => writeResult t (.reg 0 : Operand 32) 0 next
  have step : X86.Machine.step s tr ev = some (.next u) :=
    mov_r32_imm32_step s p.ready 0xb8 (by decide) 0
      (p.prefixCode head [0xc3]) (p.prefixBound head [0xc3])
  have q : Cursor c ret initial u [0xc3] :=
    p.advanceReg head [0xc3] e (by decide) step (mov_r32_imm32_ready p.ready 0xb8 0)
      (afterStep_writeResult_rip p.ready 5 (.reg 0) (fun _ => 0#32) next)
      (AgreesExcept.afterStep_writeResult s 5 0 (fun _ => 0#32) next) rfl rfl
  have zero : u.regValue .rax = 0 := by
    change (Operand.reg 0 : Operand 64).read u = _
    unfold u
    rw [Operand.read_afterStep, Operand.read_writeResult_self32]
    rfl
  exact finish (s := u) e q slot (read.of_external_eq (t := u) rfl) low zero

end Cursor

/-- Discharge all memory and return obligations for a kernel with no
outputs whose prefix leaves memory unchanged. -/
theorem readOnlyReturn [DataModel σ] [StackModel σ] {c : Call ni 0} {inv : σ → Prop}
    (e : c.Entry ret initial) (r : Resources c ret initial inv)
    (stack : c.layout.stackBase + stackReserveBytes < 2^47)
    (p : Cursor c ret initial s [0xb8,0,0,0,0,0xc3]) (mem : s.external = initial.external) :
    ∃ t, Trace c.Live (c.boundary ret) initial t ∧ inv t.external ∧ c.Exit ret initial t 0 Fin.elim0 := by
  obtain ⟨t, trace, ht, sysv, user, result⟩ :=
    p.zeroReturn e (by rw [mem, e.slot]) ((r.stack stack).of_external_eq mem) r.target
  have eq := ht.trans mem
  exact ⟨t, trace, eq.symm ▸ r.initial, sysv, user, result, by rw [eq, e.slot],
    by rw [eq]; exact e.status, fun j => j.elim0, eq.symm ▸ e.present, fun _ _ => by rw [eq]⟩

end SigabaNeo.Hardware.X86.Call
