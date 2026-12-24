import SigabaNeoHardware.X86.Layout
import SigabaNeoHardware.X86.Process
import X86Proofs.Step.Decode
import X86Proofs.Core.Operand
import Prelude.Memory.Mapping

/-!
# SysV x86-64 kernel semantics

All oracle bits, free registers, flags, bytes, CPU bindings and legal layouts
are universally quantified through the entry state. The byte-checked process
covers the ABI's 47-bit user addresses. Where the bare machine's identity map
applies we additionally require a unique return of the upstream hardware runner.
-/

namespace SigabaNeo.Hardware.X86

open X86.Machine
open X86Proofs (memLoad)
open Prelude.Execution.CallingConvention

/-- The data and placement of one invocation. -/
structure Call (ni no : ℕ) where
  program : X86Program
  params : List UInt64
  inputs : Fin ni → ByteArray
  coins : ByteArray
  sizes : Fin no → ℕ
  scratch : ℕ
  layout : X86MemLayout ni no

namespace Call

variable {ni no : ℕ} (c : Call ni no)

def readable : ℕ → Prop :=
  isReadableAddr c.program c.params.length (fun i => (c.inputs i).size) c.sizes
    c.scratch c.coins.size c.layout

def writable : ℕ → Prop := isWritableAddr c.sizes c.scratch c.layout

def executable : ℕ → Prop := isExecAddr c.program c.layout

def textBase : ℕ := c.layout.imageBase + c.program.textOffset

def sp : Addr := addr (c.layout.stackBase + stackReserveBytes - 8)

def boundary (ret : Addr) : X86.UserProcess.ReturnBoundary := ⟨ret, c.sp + 8⟩

/-- The extra pages in the anonymous reservation do not grant ABI access. -/
structure Mapped (m : Process) : Prop where
  read : ∀ a, (m.rights a).read = true ↔ c.readable a.toNat
  write : ∀ a, (m.rights a).write = true ↔ c.writable a.toNat
  execute : ∀ a, (m.rights a).execute = true ↔ c.executable a.toNat
  clean : m.badWrite = false

/-- The standard upstream identity page tables reserve 0x1000 through 0x2fff.
This condition applies only to the additional bare-machine obligation. -/
def BareLayout (ret : Addr) : Prop :=
  ret.toNat < Prelude.userAddressLimit ∧
  ∀ a, c.readable a → 0x3000 ≤ a ∧ a < Prelude.userAddressLimit

variable {σ : Type} [PhysicalMemory σ]

def Bytes (m : σ) (a : Addr) (bs : ByteArray) : Prop :=
  ∀ k (hk : k < bs.size), PhysicalMemory.read m (a + addr k) = some bs[k]

/-- The entry assumptions describe populated memory independently of success
of any step. In particular the caller supplies a real, readable return slot. -/
structure Entry [b : Bindings] (ret : Addr) (s : X86.State σ) : Prop where
  cpu : Prelude.SupportedIntegerCPU b.processor s
  ready : Prelude.ExecutionReady s
  features : X86Proofs.DecoderFeatures s
  stride : Prelude.UnitStringStride b
  smrr : Prelude.SMRRUnblocked b s
  user : s.CPL = 3
  df : Prelude.RFLAGS.DirectionFlagClear s.RFLAGS
  caller : ret.toNat < 2 ^ 47
  outside : ¬ c.readable ret.toNat
  rip : s.RIP = addr (c.textBase + c.program.entryOffset)
  rsp : s.regValue .rsp = c.sp
  rdi : s.regValue .rdi = addr c.layout.paramsAddr
  rsi : s.regValue .rsi = addr c.layout.inViewsDescAddr
  rdx : s.regValue .rdx = addr c.layout.outViewsDescAddr
  rcx : s.regValue .rcx = addr c.layout.scratchAddr
  r8 : s.regValue .r8 = addr c.layout.coinsAddr
  r9 : s.regValue .r9 = addr c.layout.statusAddr
  present : ∀ a : Addr, c.readable a.toNat → (PhysicalMemory.read s.external a).isSome
  text : Bytes s.external (addr c.textBase) c.program.text
  rodata : Bytes s.external (addr (c.layout.imageBase + c.program.rodataOffset)) c.program.rodata
  params : ∀ k (hk : k < c.params.length),
    memLoad s.external (addr (c.layout.paramsAddr + k * 8)) 64 = c.params[k].toBitVec
  input : ∀ i, memLoad s.external (addr (c.layout.inViewsDescAddr + i.val * 16)) 64 =
      addr (c.layout.inAddrs i) ∧
    memLoad s.external (addr (c.layout.inViewsDescAddr + i.val * 16 + 8)) 64 =
      addr (c.inputs i).size ∧ Bytes s.external (addr (c.layout.inAddrs i)) (c.inputs i)
  output : ∀ j, memLoad s.external (addr (c.layout.outViewsDescAddr + j.val * 16)) 64 =
      addr (c.layout.outAddrs j) ∧
    memLoad s.external (addr (c.layout.outViewsDescAddr + j.val * 16 + 8)) 64 = addr (c.sizes j)
  coins : Bytes s.external (addr c.layout.coinsAddr) c.coins
  status : memLoad s.external (addr c.layout.statusAddr) 32 = 0
  slot : memLoad s.external c.sp 64 = ret

/-- No step starts in a gap, in a caller mapping, or on another stack. -/
structure Live (s : X86.State σ) : Prop where
  user : s.CPL = 3
  code : c.executable s.RIP.toNat
  stack : inRange (s.regValue .rsp).toNat c.layout.stackBase stackReserveBytes

structure Exit (ret : Addr) (s t : X86.State σ) (status : UInt32)
    (outputs : Fin no → ByteArray) : Prop where
  sysv : SysVCalleeReturn s t ret
  user : t.CPL = 3
  result : t.regValue .rax = 0
  slot : memLoad t.external c.sp 64 = ret
  status : memLoad t.external (addr c.layout.statusAddr) 32 = status.toBitVec
  output : ∀ j, (outputs j).size = c.sizes j ∧
    Bytes t.external (addr (c.layout.outAddrs j)) (outputs j)
  present : ∀ a : Addr, c.readable a.toNat → (PhysicalMemory.read t.external a).isSome
  frame : ∀ a : Addr, ¬ c.writable a.toNat →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

def Correct (status : UInt32) (outputs : Fin no → ByteArray) : Prop :=
  ∀ [b : Bindings] (ret : Addr),
    (∀ s : X86.State Process, c.Mapped s.external → c.Entry ret s →
      ∃ t, Trace c.Live (c.boundary ret) s t ∧ c.Mapped t.external ∧
        c.Exit ret s t status outputs) ∧
    (c.BareLayout ret → ∀ s : RamState, Prelude.IdentityMappedMemory s →
      Prelude.WriteBackMemoryType b s 0 → c.Entry ret s →
      ∃ fuel t, Prelude.UniqueExecution s fuel t ∧ c.Exit ret s t status outputs)

end Call

/-- The same relational contract used by deterministic and randomized certificates. -/
def x86Semantics : RelationalSemantics X86Program where
  decode := decodeImage
  Terminates := fun prog launch params ni no inputs inAligns coins
                    sizes outAligns scratch aliases status outputs =>
    launch = none ∧ ∀ L : X86MemLayout ni no,
      AdmissibleLayout prog params.length (fun i => (inputs i).size) inAligns
        sizes outAligns scratch coins.size aliases L →
      (Call.mk prog params inputs coins sizes scratch L).Correct status outputs

end SigabaNeo.Hardware.X86
