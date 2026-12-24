import X86
import Prelude.Execution

/-!
# A bounded address space for an ABI call

Only the virtual-memory and event hooks are supplied here. The generated
machine performs instruction fetch, decoding, execution, and physical access.
An access must be allowed at *every* byte, including at page boundaries.
-/

namespace SigabaNeo.Hardware.X86

open X86.Machine X86.Helpers

abbrev Addr := BitVec 64
abbrev addr (n : Nat) : Addr := BitVec.ofNat 64 n

structure Rights where
  read : Bool
  write : Bool
  execute : Bool

structure Process where
  rights : Addr → Rights
  bytes : Addr → UInt8
  badWrite : Bool := false

namespace Process

def read (m : Process) (a : Addr) : Option UInt8 :=
  if (m.rights a).read then some (m.bytes a) else none

/-- Physical writes have no error result. Record any violation even when
the byte's value would be unchanged. The final state must have a clear flag. -/
def write (m : Process) (a : Addr) (v : UInt8) : Process :=
  { m with
    bytes := fun x => if x = a then v else m.bytes x
    badWrite := m.badWrite || !(m.rights a).write }

instance : PhysicalMemory Process where
  read := read
  write := write

def permits (access : Memory_Access_Type) (r : Rights) : Bool :=
  r.read && match access with
    | .Memory_Read => true
    | .Memory_Execute => r.execute
    | .Memory_Write | .Memory_Read_Modify_Write => r.write

def allowed (access : Memory_Access_Type) (m : Process) (a : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i => permits access (m.rights (a + addr i))

/-- Each permitted byte has its own physical address. A single contiguous
fragment also suffices for a transfer that crosses into the next page. -/
def physical (l : Address_Translation) (access : Memory_Access_Type) : Address_Translation :=
  { l with
    is_split_access := false
    translation1 := {
      size_in_bytes := l.num_bytes
      linear_address := l.linear_address
      guest_physical_address := l.linear_address
      physical_address := l.linear_address
      is_write_allowed := access == .Memory_Write || access == .Memory_Read_Modify_Write
      is_user_mode_address := true
      is_execute_disabled := access != .Memory_Execute
      is_shadow_stack_address := false
      is_guest_physical_address_valid := false
      page_pat_pcd_pwt := 0
      memory_type := .Memory_Type_Write_Back } }

def check (m : Process) (l : Address_Translation) (access : Memory_Access_Type) : Bool :=
  !l.is_shadow_stack_access && !l.is_implicit_supervisor_mode_access &&
  l.translation_cpl == 3 && 0 < l.num_bytes && l.num_bytes ≤ 4096 &&
  l.linear_address.toNat + l.num_bytes.toNat ≤ 2 ^ 47 &&
  allowed access m l.linear_address l.num_bytes.toNat

instance translation : Translate_Linear_To_Physical.Semantics Process where
  call l access := fun s =>
    if check s.external l access then (.ok (physical l access), s)
    else (.error (.externalFailure "outside the kernel ABI memory map"), s)

instance events : Handle_Vectored_Event.Semantics Process where
  call _ _ _ _ := X86.Runtime.externalFailure "unexpected event in a user kernel"

end Process

/-- A finite series of successful Intel steps up to the first return to the
caller. No failure, halt, event escape, divergence or fuel exhaustion counts
as a return. The predicate on intermediate states is checked before each step. -/
inductive Trace {σ : Type} [PhysicalMemory σ] [Bindings]
    [tr : Translate_Linear_To_Physical.Semantics σ] [ev : Handle_Vectored_Event.Semantics σ]
    (live : X86.State σ → Prop) (boundary : X86.UserProcess.ReturnBoundary) :
    X86.State σ → X86.State σ → Prop
  | last {s t} (valid : live s)
      (step : X86.Machine.step s tr ev = some (.next t))
      (rip : t.RIP = boundary.rip) (rsp : t.regValue .rsp = boundary.rsp) :
      Trace live boundary s t
  | more {s u t} (valid : live s)
      (step : X86.Machine.step s tr ev = some (.next u))
      (next : u.RIP ≠ boundary.rip ∨ u.regValue .rsp ≠ boundary.rsp)
      (rest : Trace live boundary u t) : Trace live boundary s t

end SigabaNeo.Hardware.X86
