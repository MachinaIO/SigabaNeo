import SigabaNeoHardware.X86.Transfers

/-!
# Stores into ABI buffers

An admissible layout keeps every writable byte out of the code, so a store
leaves the remaining instructions intact. Frame lemmas for `memLoad` reduce
the ABI facts after a store to those at entry.
-/

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

namespace SigabaNeo.Hardware.X86

set_option linter.concreteInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem le_alignUp (x : ℕ) : x ≤ alignUp x 4096 := by
  unfold alignUp
  simp only [show (4096 : ℕ) ≠ 0 by decide, if_false]
  omega

theorem X86Program.text_le_total (p : X86Program) :
    p.textOffset + p.text.size ≤ p.totalSize := by
  have h1 := p.hRodataAlign.1
  have h2 := p.hTotalEq
  have h3 := le_alignUp (p.textOffset + p.text.size)
  have h4 := le_alignUp (p.rodataOffset + p.rodata.size)
  omega

theorem addr_apart {x i a : ℕ} (hx : x + i < 2^64) (ha : a < 2^64) (h : x + i ≠ a) :
    addr x + BitVec.ofNat 64 i ≠ addr a := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

section Memory

variable {σ : Type} [PhysicalMemory σ]

theorem memLoad_byte {m : σ} {a : Addr} {b : UInt8} (h : PhysicalMemory.read m a = some b) :
    memLoad m a 8 = b.toBitVec := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  simp [memByte, h, storedByte]

/-- A load that misses a stored byte sees the earlier memory. -/
theorem memLoad_write_apart {m : σ} {a x : Addr} {v : UInt8} {n : ℕ}
    (other : ∀ y, y ≠ a →
      PhysicalMemory.read (PhysicalMemory.write m a v) y = PhysicalMemory.read m y)
    (apart : ∀ i < n / 8, x + BitVec.ofNat 64 i ≠ a) :
    memLoad (PhysicalMemory.write m a v) x n = memLoad m x n :=
  memLoad_congr fun i hi => by
    unfold memByte
    rw [other _ (apart i hi)]

end Memory

namespace Call

variable {ni no : ℕ} {c : Call ni no}

/-- An admissible layout never places a writable byte inside the code. -/
theorem writable_not_exec {inAligns : Fin ni → ℕ} {outAligns : Fin no → ℕ}
    {aliases : List (Fin ni × Fin no)}
    (hL : AdmissibleLayout c.program c.params.length (fun i => (c.inputs i).size) inAligns
      c.sizes outAligns c.scratch c.coins.size aliases c.layout) (a : ℕ)
    (hw : c.writable a) : ¬ c.executable a := by
  intro hx
  change inRange a (c.layout.imageBase + c.program.textOffset) c.program.text.size at hx
  have total := c.program.text_le_total
  unfold inRange at hx
  have sys := hL.sys_disjoint
  unfold Call.writable isWritableAddr at hw
  rcases hw with ⟨j, hj⟩ | hj | hj | hj
  · have h := sys.2.2 j (c.layout.imageBase, c.program.totalSize) (by simp)
    unfold DisjointRange at h
    unfold inRange at hj
    omega
  · have h := sys.1 0 4 (by simp) (by simp) (by decide)
    change DisjointRange c.layout.imageBase c.program.totalSize c.layout.scratchAddr c.scratch at h
    unfold DisjointRange at h
    unfold inRange at hj
    omega
  · have h := sys.1 0 6 (by simp) (by simp) (by decide)
    change DisjointRange c.layout.imageBase c.program.totalSize c.layout.statusAddr 4 at h
    unfold DisjointRange at h
    unfold inRange at hj
    omega
  · have h := sys.1 0 7 (by simp) (by simp) (by decide)
    change DisjointRange c.layout.imageBase c.program.totalSize c.layout.stackBase
      stackReserveBytes at h
    unfold DisjointRange at h
    unfold inRange at hj
    omega

variable {ret : Addr} {σ : Type} [PhysicalMemory σ]
  [Bindings] [tr : Translate_Linear_To_Physical.Semantics σ]
  [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {initial s : X86.State σ} {bytes : List UInt8} {inv : σ → Prop}

/-- A store to a writable byte keeps the remaining instruction bytes. -/
theorem Cursor.store_code (p : Cursor c ret initial s bytes) (r : Resources c ret initial inv)
    (sep : ∀ a, c.writable a → ¬ c.executable a) {a : Addr} (hw : c.writable a.toNat)
    (v : UInt8) (t : X86.State σ) (ht : t.external = PhysicalMemory.write s.external a v) :
    BytesAt t s.RIP bytes := by
  intro i hi
  rw [ht]
  apply r.code_write _ _ _ _ _ _ (p.code i hi)
  intro h
  apply sep _ hw
  rw [← h]
  have lo := p.lower
  have up := p.upper
  have lim := p.low
  have room : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  change inRange _ c.textBase c.program.text.size
  unfold inRange
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Call

end SigabaNeo.Hardware.X86
