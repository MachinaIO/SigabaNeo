import SigabaNeoHardware.X86.Leaf
import X86Proofs.Instructions.Mov.Generated.RM.Step
import X86Proofs.Instructions.Mov.Generated.R8M8.Step
import X86Proofs.Instructions.Mov.Generated.M8R8.Step
import X86Proofs.Instructions.Movzx.Generated.RM8.Step

/-! Symbolic execution rules for descriptor loads and single-byte transfers.
Every rule uses the upstream proof of the corresponding generated step. -/

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

namespace SigabaNeo.Hardware.X86.Call.Cursor

set_option linter.concreteInstances false
set_option backward.isDefEq.lazyWhnfCore false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {ni no : ℕ} {c : Call ni no} {ret : Addr} {σ : Type} [PhysicalMemory σ]
  [Bindings] [tr : Translate_Linear_To_Physical.Semantics σ]
  [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {initial s : X86.State σ} {tail : List UInt8}

abbrev reg (s : X86.State σ) (r : BitVec 5) : Addr :=
  (Operand.reg r : Operand 64).read s

private theorem plus0 {n : Nat} (x : BitVec n) : x + 0 = x := BitVec.add_zero x

/-- One register load, with all its side conditions supplied by a step proof. -/
private theorem load {n : Nat} (head : List UInt8) (tail : List UInt8)
    (e : c.Entry ret initial) (p : Cursor c ret initial s (head ++ tail))
    (nonempty : 0 < head.length) (allowed : permitted (head ++ tail) = true)
    (r : BitVec 5) (v : BitVec n) (ok : volatile (.reg r))
    (step : X86.Machine.step s tr ev = some (.next (afterStep s head.length fun t =>
      writeResult (dataAccess t "load") (.reg r) v (BitVec.add s.RIP (addr head.length))))) :
    ∃ t, Cursor c ret initial t tail ∧ t.external = s.external ∧
      reg t r = mergeGPR n v (reg s r) ∧ ∀ j, j ≠ r → reg t j = reg s j := by
  let next := BitVec.add s.RIP (addr head.length)
  let u := afterStep s head.length fun t => writeResult (dataAccess t "load") (.reg r) v next
  have frame := AgreesExcept.afterStep_load s head.length r (fun _ => v) next
  refine ⟨u, p.advanceReg head tail e nonempty step
    (p.ready.afterStep_load head.length r (fun _ => v) next)
    (afterStep_load_rip p.ready head.length (.reg r) (fun _ => v) next)
    frame (show (volatile (.reg r) && (volatile .rip && true)) = true by rw [ok]; rfl) rfl allowed, rfl, ?_, ?_⟩
  · unfold reg u
    rw [Operand.read_afterStep, Operand.read_writeResult_self_merge]
    rfl
  · intro j ne
    exact frame.read (r := j) (by simp [ne])

private theorem rex41 : ∀ p ∈ ([0x41] : List UInt8), ScanPrefix p := by
  simp only [List.mem_singleton]
  rintro _ rfl
  exact .inl (by unfold RexPrefix; decide)

private theorem rex4c : ∀ p ∈ ([0x4c] : List UInt8), ScanPrefix p := by
  simp only [List.mem_singleton]
  rintro _ rfl
  exact .inl (by unfold RexPrefix; decide)

/-- MOVZX EAX, byte ptr [R8]. -/
theorem coin (e : c.Entry ret initial)
    (p : Cursor c ret initial s ([0x41,0x0f,0xb6,0x00] ++ tail))
    (read : DataReadable s (s.regValue .r8) 1) :
    ∃ t, Cursor c ret initial t tail ∧ t.external = s.external := by
  let head : List UInt8 := [0x41,0x0f,0xb6,0x00]
  have rd : DataReadable s (s.regValue .r8 + 0) 1 := by rwa [plus0]
  have step := movzx_r_m8_step_data s p.ready [0x41] rex41 (by decide) 32 (.inr rfl)
    rfl rfl rfl rfl 0 (.base 8 .none) (by unfold AddrMode.Valid; decide)
    (AddrContext.toSeg ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (p.prefixCode head tail)
    (p.prefixBound head tail) rd
  obtain ⟨t, q, mem, _⟩ := load head tail e p (by decide) rfl 0
    (movzxSpec 32 (memLoad s.external (s.regValue .r8 + 0) 8)) rfl step
  exact ⟨t,q,mem⟩

/-- REX.WR MOV into a volatile extended register from a plain base register. -/
theorem pointer (base : BitVec 4) (dst : BitVec 3) (e : c.Entry ret initial)
    (p : Cursor c ret initial s ([0x4c,0x8b,(AddrMode.base base .none).modrm dst] ++ tail))
    (valid : (AddrMode.base base .none).Valid) (lo : (AddrMode.base base .none).rexB = 0)
    (ok : volatile (.reg (gprNumber 0 1 dst)))
    (read : DataReadable s (AddrMode.reg64 base s) 8) :
    ∃ t, Cursor c ret initial t tail ∧ t.external = s.external ∧
      reg t (gprNumber 0 1 dst) = memLoad s.external (AddrMode.reg64 base s) 64 ∧
      ∀ j, j ≠ gprNumber 0 1 dst → reg t j = reg s j := by
  let head : List UInt8 := [0x4c,0x8b,(AddrMode.base base .none).modrm dst]
  have rd : DataReadable s (AddrMode.reg64 base s + 0) 8 := by rwa [plus0]
  have step := mov_r_m_step_data s p.ready [0x4c] rex4c (by decide) 64 (.inl rfl)
    rfl rfl rfl rfl dst (.base base .none) valid
    (AddrContext.toSeg ⟨rfl,rfl,rfl,rfl,lo.symm,rfl⟩) (p.prefixCode head tail)
    (p.prefixBound head tail) rd
  obtain ⟨t,q,mem,value,other⟩ := load head tail e p (by exact Nat.zero_lt_succ 2) rfl
    (gprNumber 0 1 dst) (memLoad s.external (AddrMode.reg64 base s + 0) 64) ok step
  rw [mergeGPR_64, plus0] at value
  exact ⟨t,q,mem,value,other⟩

/-- MOV AL, byte ptr [R10]. -/
theorem byteLoad (e : c.Entry ret initial)
    (p : Cursor c ret initial s ([0x41,0x8a,0x02] ++ tail))
    (read : DataReadable s (reg s 10) 1) :
    ∃ t, Cursor c ret initial t tail ∧ t.external = s.external ∧
      (reg t 0).setWidth 8 = memLoad s.external (reg s 10) 8 ∧ reg t 11 = reg s 11 := by
  let head : List UInt8 := [0x41,0x8a,0x02]
  have rd : DataReadable s (reg s 10 + 0) 1 := by rwa [plus0]
  have step := mov_r8_m8_step_data s p.ready [0x41] rex41 (by decide)
    rfl rfl rfl 0 (.base 10 .none) (by unfold AddrMode.Valid; decide)
    (AddrContext.toSeg ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (.inl rfl)
    (p.prefixCode head tail) (p.prefixBound head tail) rd
  obtain ⟨t,q,mem,value,other⟩ := load head tail e p (by decide) rfl 0
    (memLoad s.external (reg s 10 + 0) 8) rfl step
  refine ⟨t,q,mem,?_,other 11 (by decide)⟩
  rw [value, setWidth_mergeGPR8, plus0]

/-- MOV byte ptr [R11], AL. The caller proves the store misses the code. -/
theorem byteStore (e : c.Entry ret initial)
    (p : Cursor c ret initial s ([0x41,0x88,0x03] ++ tail))
    (write : DataWritable s (reg s 11) 1)
    (code : ∀ t : X86.State σ,
      t.external = PhysicalMemory.write s.external (reg s 11) (UInt8.ofBitVec ((reg s 0).setWidth 8)) →
      BytesAt t s.RIP ([0x41,0x88,0x03] ++ tail)) :
    ∃ t, Cursor c ret initial t tail ∧
      t.external = PhysicalMemory.write s.external (reg s 11) (UInt8.ofBitVec ((reg s 0).setWidth 8)) := by
  let head : List UInt8 := [0x41,0x88,0x03]
  let next := BitVec.add s.RIP 3#64
  let v := (reg s 0).setWidth 8
  have wr : DataWritable s (reg s 11 + 0) 1 := by rwa [plus0]
  let u := afterStep s 3 fun t =>
    writeResult (dataAccess t "store") (.mem (reg s 11 + 0)) v next
  have step : X86.Machine.step s tr ev = some (.next u) :=
    mov_m8_r8_step s p.ready [0x41] rex41 (by decide)
      rfl rfl rfl 0 (.base 11 .none) (by unfold AddrMode.Valid; decide)
      (AddrContext.toSeg ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (.inl rfl)
      (p.prefixCode head tail) (p.prefixBound head tail) wr
  have mem : u.external = PhysicalMemory.write s.external (reg s 11) (UInt8.ofBitVec v) := by
    change memStore s.external (reg s 11 + 0) v = _
    rw [plus0]
    change PhysicalMemory.write s.external (reg s 11 + 0) (UInt8.ofNat (v.toNat >>> 0)) = _
    rw [plus0, Nat.shiftRight_zero]
    congr 1
    exact UInt8.toBitVec_inj.mp (by simp)
  exact ⟨u, p.advance head tail e (by decide) step
    (p.ready.afterStep_store 3 _ v next wr.low wr.safe)
    (afterStep_store_rip p.ready 3 _ v next)
    (AgreesExcept.afterStep_store s 3 _ v next) rfl (code u mem), mem⟩

end SigabaNeo.Hardware.X86.Call.Cursor
