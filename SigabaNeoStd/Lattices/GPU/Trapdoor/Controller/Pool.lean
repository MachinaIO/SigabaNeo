import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Store
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Schedules

/-! # Allocation sizes, placement and pointers of each controller -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


inductive Role where
  | key | sample
  deriving DecidableEq

def Role.keySlot : Role → ℕ
  | .key => 6
  | .sample => 7

def sizes (s : Shape) : Role → ℕ → ℕ
  | .key, 3 => 8*(s.m*s.cells)
  | .key, 4 => 8*s.keyWords
  | .key, 6 => s.keyBytes
  | .sample, 3 => s.drawBytes+s.workBytes
  | .sample, 4 => 8*max s.perturbWords s.onlineWords
  | .sample, 6 => s.outBytes
  | .sample, 7 => s.keyBytes
  | .sample, 8 => s.targetBytes
  | _, _ => 0

def Buffers.addresses (u : Buffers) (m : Role) : Addresses :=
  ⟨u.base m.keySlot,u.base 4,u.base 3,u.base 3,u.base 8,u.base 6⟩

structure Setup (s : Shape) (m : Role) (u : Buffers) : Prop where
  shape : s.Valid
  valid : u.Valid
  size : u.size = sizes s m

/-- One possible allocation order. Only simultaneous resident storage is
needed, regardless of the number of proposals or refinements. -/
def baseOf (size : ℕ → ℕ) : ℕ → ℕ
  | 0 => ptxHeapBase
  | k+1 => baseOf size k + (size k+15)/16*16

def pool (s : Shape) (m : Role) : Buffers :=
  ⟨baseOf (sizes s m),sizes s m⟩

def Fits (s : Shape) (m : Role) := baseOf (sizes s m) 9 ≤ 2^64

variable {s : Shape} {m : Role} {u : Buffers} {k b w n p : ℕ} {B : Bank}

theorem available (v : s.Valid) (h : Fits s m) : Setup s m (pool s m) := by
  have mono : Monotone (baseOf (sizes s m)) :=
    monotone_nat_of_le_succ fun i => by rw [baseOf]; omega
  have le : ∀ i j : ℕ, i < j → baseOf (sizes s m) i + sizes s m i ≤ baseOf (sizes s m) j := by
    intro i j lt
    refine le_trans ?_ (mono lt)
    rw [baseOf]
    omega
  refine ⟨v,⟨fun i _ => mono (Nat.zero_le i),fun i hi => (le i 9 hi).trans h,?_,?_⟩,rfl⟩
  · intro i hi
    clear hi
    change baseOf (sizes s m) i % 16 = 0
    induction i with
    | zero => rw [baseOf,ptxHeapBase]; decide
    | succ i ih => rw [baseOf,Nat.add_mul_mod_self_right,ih]
  · intro i _ j _ ne
    exact (lt_or_gt_of_ne ne).imp (le i j) (le j i)

namespace Setup

theorem room (h : Setup s m u) (hk : k < 9) : u.base k + sizes s m k ≤ 2^64 := by
  rw [← h.size]
  exact h.valid.bound k hk

theorem key (h : Setup s .key u) : (u.addresses .key).Key s :=
  ⟨h.room (k:=6) (by decide),h.room (k:=4) (by decide),h.room (k:=3) (by decide)⟩

theorem draw (h : Setup s .sample u) : (u.addresses .sample).Draw s := by
  refine ⟨h.room (k:=7) (by decide),?_⟩
  change u.base 3 + s.drawBytes + s.workBytes ≤ 2^64
  rw [Nat.add_assoc]
  exact h.room (k:=3) (by decide)

theorem perturb (h : Setup s .sample u) : (u.addresses .sample).coins+8*s.perturbWords ≤ 2^64 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (le_max_left _ s.onlineWords)) _)
    (h.room (k:=4) (by decide))

theorem keySize (h : Setup s m u) : u.size m.keySlot = s.keyBytes := by
  rw [h.size]
  cases m <;> rfl

theorem aligned (h : Setup s m u) (hk : k < 9) : u.base k % 16 = 0 := h.valid.align _ hk

theorem region (h : Setup s m u) (hk : k < 9) (ptr : p = u.base k + b)
    (align : b%w = 0) (mul : w ∣ 16) (fit : b+w*n ≤ sizes s m k) :
    Region (u.heap B) k b w n p := by
  refine u.region hk ptr ?_ (by rw [h.size]; exact fit)
  have div := dvd_trans mul (Nat.dvd_of_mod_eq_zero (h.aligned hk))
  rw [ptr, Nat.add_mod, Nat.mod_eq_zero_of_dvd div,align,Nat.zero_add,Nat.zero_mod]

theorem keyRegion (h : Setup s m u) (align : b%w = 0) (mul : w ∣ 16)
    (fit : b+w*n ≤ s.keyBytes) :
    Region (u.heap B) m.keySlot b w n ((u.addresses m).key+b) := by
  refine h.region (by cases m <;> decide) rfl align mul ?_
  cases m <;> exact fit

theorem keySlot (m : Role) : m.keySlot < 9 := by cases m <;> decide

end Setup

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
