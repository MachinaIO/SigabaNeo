import SigabaNeoHardware.X86.Layout
import SigabaNeoHardware.X86.Process
import X86Proofs.Step.Decode
import X86Proofs.Core.Operand
import Prelude.Memory.Mapping

/-!
# SysV x86-64 kernel semantics

Oracle bits, legal layouts, bytes, and the registers and CPU properties that
`Call.Entry` leaves free are universally quantified. `Prelude.SupportedIntegerCPU`
fixes some values that differ on real systems, such as segment selectors. Kernels
are therefore limited to instructions that cannot observe them. The byte-checked process
covers the ABI's 47-bit user addresses. Where the bare machine's identity map
applies we additionally require a unique return of the upstream hardware runner.
-/

namespace SigabaNeo.Hardware.X86

open X86.Machine
open X86Proofs (memLoad)
open Prelude.Execution.CallingConvention

/-- Ordinary integer, memory and near control-flow opcodes, after REX, segment,
address-size or LOCK prefixes.
Excluded instructions could read selectors, CPUID or other state fixed by the
entry assumptions, or return with TF or AC changed. The 66, F2 and F3 prefixes
are excluded because Intel and AMD disagree on some uses, such as 66 before a
near branch and F3 REX.B 90. The machine still decodes the whole instruction,
so this check alone does not make an encoding valid. -/
def permitted : List UInt8 → Bool
  | [] => false
  | op :: rest =>
    if op &&& 0xf0 == 0x40 || [0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65, 0x67,
        0xf0].contains op then permitted rest
    else if op == 0x0f then
      match rest with
      | [] => false
      | op :: _ =>
        op &&& 0xf0 == 0x40 || op &&& 0xe0 == 0x80 ||            -- CMOVcc, Jcc, SETcc
        [0x1f, 0xaf, 0xb6, 0xb7, 0xbe, 0xbf].contains op ||      -- NOP, IMUL, MOVZX, MOVSX
        op &&& 0xf8 == 0xc8                                      -- BSWAP
    else if op == 0xff then
      match rest with
      | [] => false
      | modrm :: _ => modrm &&& 0x38 != 0x18 && modrm &&& 0x38 != 0x28  -- no far CALL/JMP
    else
      (op < 0x40 && op &&& 7 < 6) || op &&& 0xf0 == 0x50 ||      -- ALU, PUSH, POP
      op &&& 0xf0 == 0x70 || op &&& 0xf0 == 0xb0 ||              -- Jcc, MOV immediate
      (0x80 ≤ op && op ≤ 0x8b && op != 0x82) ||                  -- ALU, TEST, XCHG, MOV
      (0xd0 ≤ op && op ≤ 0xd3) ||                                -- shifts and rotates
      [0x63, 0x68, 0x69, 0x6a, 0x6b,                             -- MOVSXD, PUSH, IMUL
       0x8d, 0x8f, 0x90, 0x98, 0x99, 0xa8, 0xa9,                 -- LEA, POP, NOP, CDQE, CQO, TEST
       0xc0, 0xc1, 0xc3, 0xc6, 0xc7, 0xc9,                       -- shifts, RET, MOV, LEAVE
       0xe8, 0xe9, 0xeb, 0xf6, 0xf7, 0xfe].contains op           -- CALL, JMP, unary groups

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

/-- No step starts in a gap, in a caller mapping, or on another stack. Text is
never writable, so the program bytes at RIP are the ones the machine fetches. -/
structure Live (s : X86.State σ) : Prop where
  user : s.CPL = 3
  code : c.executable s.RIP.toNat
  instruction : permitted (c.program.text.data.toList.drop (s.RIP.toNat - c.textBase))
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
