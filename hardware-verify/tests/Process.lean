import SigabaNeoHardware.X86
import Mathlib.Tactic.IntervalCases

/-! Executable regression checks with concrete processor inputs. These
bindings are used only in tests. The certificate quantifies over all
bindings meeting the ABI preconditions. -/

open X86 X86.Machine X86.Helpers X86.UserProcess
open SigabaNeo.Hardware.X86

namespace RuntimeChecks

def bits (i : Nat) : Bool := i % 3 == 0

def regs (sp : Addr) : Vector Addr 16 := (Vector.replicate 16 0).set 4 sp

def query : Cpuid.Query := fun _ _ leaf _ =>
  .ok <| match leaf with
  | 0 => (7, 0, 0, 0)
  | 1 => (0, 0, 0, 0x06811040)
  | 0x80000000 => (0x80000008, 0, 0, 0)
  | 0x80000001 => (0, 0, 0, 0x24000000)
  | 0x80000008 => (0x3034, 0, 0, 0)
  | _ => (0, 0, 0, 0)

def processorResult := Processor.initialize query
  (Profile.initialState .user bits () (regs 0) 0 default 0 0) default 64

private def unsupported {m : Type → Type} [Monad m] [MonadExcept (Runtime.Error Empty) m] {α : Type} :
    m α := throw (.externalFailure "outside this integer test")

@[instance_reducible] def testBindings (cpu : Processor) : Bindings where
  processor := cpu
  numerical := {
    reciprocal := ⟨fun _ => unsupported⟩
    reciprocalSqrt := ⟨fun _ => unsupported⟩
    exp2m1 := ⟨fun _ => unsupported⟩
    sin := ⟨fun _ => unsupported⟩
    cos := ⟨fun _ => unsupported⟩
    sincos := ⟨fun _ => unsupported⟩
    tan := ⟨fun _ => unsupported⟩
    atan2 := ⟨fun _ _ => unsupported⟩
    mulLog2 := ⟨fun _ _ => unsupported⟩
    mulLog2p1 := ⟨fun _ _ => unsupported⟩ }
  remainderReduction := .fixed 0
  fxsave := .ofFunctions (fun _ _ => 0) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => ⟨none,0,none,none⟩) (fun _ _ => ⟨none⟩) (fun _ _ => false) (fun _ _ => false)
  compareMemory := .fixed false false false
  stackReturn := .fixed false false
  memoryType := .default
  cacheControl := .unavailable
  msrReadAllowedFallback := inferInstance
  msrWriteAllowedFallback := inferInstance
  msrReadFallback := inferInstance
  msrWriteBehaviorFallback := inferInstance
  msrCommitFallback := inferInstance
  portRead := inferInstance
  portWrite := inferInstance
  invalidateAllTranslations := inferInstance
  invalidateTranslations := inferInstance
  cacheInvalidate := inferInstance
  cacheFlush := inferInstance
  cacheWriteback := inferInstance
  prefetch := Bindings.Cache.ignorePrefetch
  stringStride := ⟨fun _ _ => pure 1⟩
  timestamp := inferInstance
  daz16 := ⟨fun _ => unsupported⟩
  ftz16 := ⟨fun _ => unsupported⟩

def base : Nat := 2 ^ 44
def slot : Nat := base + 0x3000
def caller : Nat := base + 0x5000

def state (bytes : Array UInt8) : X86.State Process :=
  let memory : Process := {
    rights := fun a =>
      let code := base ≤ a.toNat && a.toNat < base + bytes.size
      let stack := slot ≤ a.toNat && a.toNat < slot + 8
      ⟨code || stack, stack, code⟩
    bytes := fun a =>
      if slot ≤ a.toNat then UInt8.ofNat (caller >>> ((a.toNat - slot) * 8))
      else bytes[a.toNat-base]?.getD 0 }
  Profile.initialState .user bits memory (regs (addr slot)) (addr base) default 0 0

def run (bytes : Array UInt8) (fuel : Nat) : Option (X86.State Process) := do
  let cpu ← processorResult.toOption
  let _ := testBindings cpu
  let mut s := state bytes
  for _ in [:fuel] do
    let some (.next t) := X86.Machine.step s Process.translation Process.events | none
    s := t
  return s

#guard processorResult.toOption.isSome
#guard (run #[0xb8,0,0,0,0,0xc3] 2).any fun t =>
  t.RIP == addr caller && t.regValue .rsp == addr (slot+8) && t.regValue .rax == 0
-- Missing displacement/SIB byte and partial immediate.
#guard (run #[0x48,0x8b,4] 1).isNone
#guard (run #[0xb8,0,0,0] 1).isNone
-- A read of address zero, a store to RX text, and a load spanning the
-- last stack byte and the unmapped page must fail at the offending step.
#guard (run #[0x48,0x8b,0x00] 1).isNone
#guard (run #[0x88,0x05,0xfa,0xff,0xff,0xff] 1).isNone
#guard (run #[0x48,0x8b,0x44,0x24,0x01] 1).isNone
#guard (run #[0x48,0x8b,0x04,0x24] 1).any fun t => t.regValue .rax == addr caller

-- Exercise the upstream page walker and runner at a separate low address.
def bareReturns : Bool := Id.run do
  let .ok cpu := processorResult | return false
  let _ := testBindings cpu
  let code : List UInt8 := [0xb8,0,0,0,0,0xc3]
  let memory := code.zipIdx.foldl (fun (m : Ram) (v,i) => m.insert (addr (0x40000+i)) v)
    (Profile.writeEntry Ram.empty 0x60000 0x50000)
  let input : StateView := ⟨regs 0x60000, 0x40000, default, memory, 0⟩
  let .ok (initial, _) := Profile.initializeMapped cpu .user [⟨0, 2^32⟩] 0x1000 bits input
    | return false
  let .ok boundary := Prelude.nearReturn64Boundary initial | return false
  let some (.outOfFuel _) := Runner.run boundary 1 initial | return false
  let some (.returned t) := Runner.run boundary 2 initial | return false
  return t.RIP == 0x50000 && t.regValue .rsp == 0x60008 && t.regValue .rax == 0

#guard bareReturns


/-! The ABI entry assumptions are satisfiable, with every kind of region
nonempty. Certificates over all entry states are therefore not vacuous. -/
namespace EntryWitness

set_option maxRecDepth 100000

def program : X86Program :=
  ⟨"witness", 0, 4096, ⟨#[0xc3]⟩, 8192, ⟨#[7]⟩, 12288, by decide, by decide, by decide,
    by decide, by decide⟩

def layout : X86MemLayout 1 1 where
  imageBase := 0x100000
  paramsAddr := 0x200000
  inViewsDescAddr := 0x210000
  outViewsDescAddr := 0x220000
  inAddrs := fun _ => 0x230000
  outAddrs := fun _ => 0x240000
  scratchAddr := 0x250000
  coinsAddr := 0x260000
  statusAddr := 0x270000
  stackBase := 0x300000

def call : Call 1 1 :=
  ⟨program, [5], fun _ => ⟨#[9]⟩, ⟨#[3]⟩, fun _ => 1, 16, layout⟩

theorem admissible : AdmissibleLayout program 1 (fun _ : Fin 1 => 1) (fun _ => 1)
    (fun _ : Fin 1 => 1) (fun _ => 1) 16 1 [] layout where
  image_lo := by decide
  image_hi := by decide
  image_align := by decide
  params_lo := by decide
  params_hi := by decide
  params_align := by decide
  inDesc_lo := by decide
  inDesc_hi := by decide
  inDesc_align := by decide
  outDesc_lo := by decide
  outDesc_hi := by decide
  outDesc_align := by decide
  in_bounds := by decide
  out_bounds := by decide
  scratch_lo := by decide
  scratch_hi := by decide
  scratch_align := by decide
  coins_lo := by decide
  coins_hi := by decide
  coins_align := by decide
  status_lo := by decide
  status_hi := by decide
  status_align := by decide
  stack_lo := by decide
  stack_hi := by decide
  stack_align := by decide
  sys_disjoint := by
    unfold DisjointRange
    refine ⟨?_, by decide, by decide⟩
    intro a b ha hb
    change a < 8 at ha
    change b < 8 at hb
    interval_cases a <;> interval_cases b <;> decide
  out_disjoint := by unfold DisjointRange; decide
  in_out_alias := by unfold DisjointRange; decide

def within (a base len : Nat) : Bool := base ≤ a && a < base + len

def writeb (a : Nat) : Bool :=
  within a 0x240000 1 || within a 0x250000 16 || within a 0x270000 4 || within a 0x300000 0x100000

def execb (a : Nat) : Bool := within a 0x101000 1

def readb (a : Nat) : Bool :=
  writeb a || execb a || within a 0x102000 1 || within a 0x200000 8 || within a 0x210000 16 ||
  within a 0x220000 16 || within a 0x260000 1 || within a 0x230000 1

def ret : Addr := 0x500000

/-- Little-endian initial words, followed by the single-byte regions. -/
def byte (a : Nat) : UInt8 :=
  let word (base value : Nat) := UInt8.ofNat (value >>> ((a - base) * 8))
  if within a 0x200000 8 then word 0x200000 5
  else if within a 0x210000 8 then word 0x210000 0x230000
  else if within a 0x210008 8 then word 0x210008 1
  else if within a 0x220000 8 then word 0x220000 0x240000
  else if within a 0x220008 8 then word 0x220008 1
  else if within a 0x3ffff8 8 then word 0x3ffff8 0x500000
  else if a = 0x101000 then 0xc3
  else if a = 0x102000 then 7
  else if a = 0x230000 then 9
  else if a = 0x260000 then 3
  else 0

def memory : Process where
  rights a := ⟨readb a.toNat, writeb a.toNat, execb a.toNat⟩
  bytes a := byte a.toNat

def registers : Vector Addr 16 :=
  #v[0, 0x250000, 0x220000, 0, 0x3ffff8, 0, 0x210000, 0x200000,
     0x260000, 0x270000, 0, 0, 0, 0, 0, 0]

def initial : X86.State Process :=
  Profile.initialState .user bits memory registers 0x101000 default 0 0

theorem write_iff (a : Nat) : writeb a = true ↔ call.writable a := by
  simp [writeb, within, Call.writable, isWritableAddr, inRange, call, layout, stackReserveBytes, or_assoc]

theorem exec_iff (a : Nat) : execb a = true ↔ call.executable a := by
  simp [execb, within, Call.executable, isExecAddr, inRange, call, layout, program, ByteArray.size]

theorem read_iff (a : Nat) : readb a = true ↔ call.readable a := by
  have hw := write_iff a
  have he := exec_iff a
  simp only [Call.writable, Call.executable] at hw he
  simp only [readb, Bool.or_eq_true, hw, he, Call.readable, isReadableAddr]
  simp [within, inRange, call, layout, program, ByteArray.size, or_assoc]

theorem mapped : call.Mapped memory :=
  ⟨fun a => read_iff a.toNat, fun a => write_iff a.toNat, fun a => exec_iff a.toNat, rfl⟩

@[instance_reducible] def cpu : Processor := processorResult.toOption.get (by rfl)

theorem byte_read {a : Nat} (ha : a < 2 ^ 64) (h : readb a = true) :
    PhysicalMemory.read memory (addr a) = some (byte a) := by
  change (if readb (addr a).toNat then some (byte (addr a).toNat) else none) = _
  rw [show (addr a).toNat = a from Nat.mod_eq_of_lt ha, ite_eq_left h]

theorem single {base : Nat} {v : UInt8} (hb : base < 2 ^ 64) (hr : readb base = true)
    (hv : byte base = v) : Call.Bytes memory (addr base) ⟨#[v]⟩ := by
  intro k hk
  have : k = 0 := by change k < 1 at hk; omega
  subst this
  change PhysicalMemory.read memory (addr base + addr 0) = some v
  rw [show addr base + addr 0 = addr base from BitVec.add_zero _, byte_read hb hr, hv]

theorem entry : let _ := testBindings cpu; call.Entry ret initial := by
  let _ := testBindings cpu
  constructor
  case cpu =>
    constructor
    all_goals first
      | rfl
      | decide
      | repeat' constructor
  case ready => constructor <;> first | rfl | constructor <;> rfl
  case features => constructor <;> exact ⟨_, rfl⟩
  case stride => intro _ _ _ _ _; rfl
  case smrr => intro _; rfl
  case user => rfl
  case df => constructor; rfl
  case caller => decide
  case outside => exact fun h => absurd ((read_iff _).mpr h) (by decide)
  case present =>
    intro a h
    change (if readb a.toNat then some (byte a.toNat) else none).isSome
    rw [ite_eq_left ((read_iff _).mpr h)]; rfl
  case text => exact single (by decide) (by decide) (by decide)
  case rodata => exact single (by decide) (by decide) (by decide)
  case coins => exact single (by decide) (by decide) (by decide)
  case params =>
    intro k hk
    have : k = 0 := by change k < 1 at hk; omega
    subst this
    change X86Proofs.memLoad memory (addr 0x200000) 64 = 5
    decide
  case input =>
    intro i; fin_cases i
    exact ⟨by decide, by decide, single (by decide) (by decide) (by decide)⟩
  case output => intro j; fin_cases j; exact ⟨by decide, by decide⟩
  case status => decide
  case slot => decide
  all_goals rfl

/-- One admissible call has a mapped initial state meeting every assumption. -/
theorem satisfiable : ∃ (_ : Bindings) (r : Addr) (s : X86.State Process),
    call.Mapped s.external ∧ call.Entry r s :=
  ⟨testBindings cpu, ret, initial, mapped, entry⟩
end EntryWitness

end RuntimeChecks
