import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Bank

/-! # Allocated bytes of the two native sampler interfaces -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


/-- Slots 0, 1, 2 and 5 are unused. Scratch, tape, output, key and target
are at their ordinary Lachesis ABI indices. The key is slot 6 when written
and slot 7 when read. -/
structure Buffers where
  base : ℕ → ℕ
  size : ℕ → ℕ

namespace Buffers

variable (u : Buffers) (B : Bank)

def allocation (k : ℕ) : Alloc := ⟨u.base k,u.size k,fun j => some (B k j)⟩

def heap := List.ofFn fun k : Fin 9 => u.allocation B k

@[simp] theorem length : (u.heap B).length = 9 := List.length_ofFn

theorem slot {k : ℕ} (hk : k < 9) : (u.heap B)[k]? = some (u.allocation B k) := by
  simp only [heap,List.getElem?_ofFn,hk,↓reduceDIte]

theorem size_eq (i : Fin (u.heap B).length) : (u.heap B)[i].size = u.size i := by
  have h := u.slot B (k:=i) (by simpa only [length] using i.isLt)
  rw [List.getElem?_eq_getElem i.isLt] at h
  exact congrArg Alloc.size (Option.some.inj h)

structure Valid : Prop where
  lower : ∀ k < 9, ptxHeapBase ≤ u.base k
  bound : ∀ k < 9, u.base k + u.size k ≤ 2^64
  align : ∀ k < 9, u.base k % 16 = 0
  disjoint : ∀ k < 9, ∀ i < 9, k ≠ i →
    u.base k + u.size k ≤ u.base i ∨ u.base i + u.size i ≤ u.base k

variable {u B} {k j b w v n p : ℕ} {M : Mem} {ℓ : KLaunch} {d : KDecoded}

theorem identify {A : Alloc} (h : (u.heap B)[k]? = some A) :
    k < 9 ∧ u.allocation B k = A := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  have hk : k < 9 := by simpa only [length] using lt
  exact ⟨hk,Option.some.inj ((u.slot B hk).symm.trans h)⟩

theorem Valid.placed (h : u.Valid) (B : Bank) : Placed (u.heap B) := by
  constructor
  · intro A mem
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,rfl⟩ := identify hk
    exact h.lower k lt
  · intro A mem
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,rfl⟩ := identify hk
    exact h.bound k lt
  · intro k i A A' ak ai ne
    obtain ⟨lk,rfl⟩ := identify ak
    obtain ⟨li,rfl⟩ := identify ai
    exact h.disjoint k lk i li ne

theorem region (u : Buffers) {k b w n p : ℕ} {B : Bank}
    (hk : k < 9) (ptr : p = u.base k + b) (align : p%w = 0) (fit : b+w*n ≤ u.size k) :
    Region (u.heap B) k b w n p :=
  ⟨_,u.slot B hk,ptr,align,fit⟩

theorem bounds (h : Region (u.heap B) k b w n p) : k < 9 ∧ b+w*n ≤ u.size k := by
  obtain ⟨_,slot,_,_,fit⟩ := h
  obtain ⟨hk,rfl⟩ := identify slot
  exact ⟨hk,fit⟩

def Initial (_u : Buffers) (B : Bank) (M : Mem) :=
  ∀ k < 9, ∀ j, M (.heap k j) = Bank.memory B (.heap k j)

theorem initial (h : ℓ.allocs = u.heap B) (d : KDecoded) : u.Initial B (ℓ.init d) := by
  intro k hk j
  change (match ℓ.allocs[k]?.bind (·.init j) with
    | some n => Val.num n.val
    | none => Val.leftover) = _
  rw [h,u.slot B hk]
  rfl

theorem Initial.atWord (h : u.Initial B M) (hk : k < 9)
    (x : Word.At (Bank.memory B) k b w v) : Word.At M k b w v :=
  ⟨x.1,fun j hj => (h k hk _).trans (x.2 j hj)⟩

theorem Initial.word (h : u.Initial B M) (hk : k < 9) (b w : ℕ) :
    Word.At M k b w (Bank.word B k b w) := h.atWord hk (Bank.read ..)

theorem Initial.array (h : u.Initial B M) (hk : k < 9) (b w n : ℕ) :
    ArrayAt M k b w n (Bank.array B k b w) := fun _ _ => h.word hk _ _

theorem Initial.tape (h : u.Initial B M) (b n : ℕ) :
    ArrayAt M 4 b 8 n (fun i => (Bank.tape B b i).val) :=
  h.array (by decide) b 8 n

/-- A readback has no bytes beyond the allocated intervals. -/
def save (u : Buffers) (M : Mem) : Bank := fun k j =>
  if k < 9 ∧ j < u.size k then Bank.byte (M (.heap k j)) else 0

theorem readBack (u : Buffers) (hk : k < 9) (fit : b+w ≤ u.size k)
    (a : Word.At M k b w v) : Word.At (Bank.memory (u.save M)) k b w v := by
  refine ⟨a.1,fun j hj => ?_⟩
  have inRange : b+j < u.size k := by omega
  have hb : bits v (8*j) 8 < 256 := Nat.mod_lt _ (by decide : 0 < 2^8)
  simp only [save,Bank.memory,hk,inRange,and_self,ite_true,a.2 j hj,Bank.byte,Nat.mod_eq_of_lt hb]

theorem readArray (u : Buffers) {f : ℕ → ℕ} (hk : k < 9) (fit : b+w*n ≤ u.size k)
    (a : ArrayAt M k b w n f) : ArrayAt (Bank.memory (u.save M)) k b w n f := by
  intro i hi
  have := Nat.mul_le_mul_left w hi
  rw [Nat.mul_succ] at this
  exact u.readBack hk (by omega) (a i hi)

theorem kept (u : Buffers) (hk : k < 9) (hj : j < u.size k)
    (eq : M (.heap k j) = Bank.memory B (.heap k j)) : u.save M k j = B k j := by
  rw [save,ite_eq_left ⟨hk,hj⟩,eq]
  exact Bank.byte_num _

end Buffers

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
