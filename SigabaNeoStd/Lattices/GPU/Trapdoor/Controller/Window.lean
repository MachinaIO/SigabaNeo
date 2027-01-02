import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Pool

/-! # Byte intervals of strided polynomial batches -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


/-- Inclusive start and byte count. A window can span the gaps between
successive polynomials without granting write access to the gaps. -/
structure Window (u : Buffers) (a : Span) (w len : ℕ) : Prop where
  slot : a.slot < 9
  align : a.start % w = 0
  room : a.start + len ≤ u.size a.slot

def apart (a : Span) (len : ℕ) (b : Span) (cnt : ℕ) :=
  a.slot ≠ b.slot ∨ a.start+len ≤ b.start ∨ b.start+cnt ≤ a.start

def inside (a : Span) (len : ℕ) (l : Loc) :=
  ∃ j < len, l = .heap a.slot (a.start+j)

def add (a : Span) (j : ℕ) : Span := ⟨a.slot,a.start+j⟩
def ptr (u : Buffers) (a : Span) := u.base a.slot + a.start

variable {u : Buffers} {a b c : Span} {s : Shape} {m : Role}
  {w len cnt n i j t v y z : ℕ} {l : Loc} {B : Bank}

theorem inside.ofRegion (x : a.region w n l) : inside a (w*n) l := Span.bounds x

theorem inside.ofBytes (x : bytes a.slot a.start w l) : inside a w l := x

theorem inside.widen (x : inside a len l) (h : len ≤ cnt) : inside a cnt l := by
  obtain ⟨i,hi,eq⟩ := x
  exact ⟨i,hi.trans_le h,eq⟩

theorem inside.offset (x : inside (add a i) len l) (h : i+len ≤ cnt) : inside a cnt l := by
  obtain ⟨j,hj,rfl⟩ := x
  exact ⟨i+j,by omega,by simp only [add,Nat.add_assoc]⟩

theorem apart.exclude (h : apart a len b cnt) (x : inside a len l) (y : inside b cnt l) :
    False := by
  obtain ⟨i,hi,rfl⟩ := x
  obtain ⟨j,hj,eq⟩ := y
  obtain ⟨e,f⟩ := Loc.heap.inj eq
  unfold apart at h
  omega

theorem apart.symm (h : apart a len b cnt) : apart b cnt a len := by
  unfold apart at *
  omega

theorem Window.trim (h : Window u a w len) (le : cnt ≤ len) : Window u a w cnt :=
  ⟨h.slot,h.align,by have := h.room; omega⟩

theorem Window.offset (h : Window u a w len) (le : i+cnt ≤ len) (mul : w ∣ i) :
    Window u (add a i) w cnt := by
  refine ⟨h.slot,?_,?_⟩
  · simp only [add]
    rw [Nat.add_mod,h.align,Nat.mod_eq_zero_of_dvd mul,Nat.zero_add,Nat.zero_mod]
  · have := h.room; simp only [add]; omega

theorem Window.region (h : Window u a w len) (v : u.Valid)
    (div : w ∣ 16) (fit : w*n ≤ len) :
    Region (u.heap B) a.slot a.start w n (ptr u a) := by
  refine u.region h.slot rfl ?_ (h.trim fit).room
  have hb := dvd_trans div (Nat.dvd_of_mod_eq_zero (v.align _ h.slot))
  rw [ptr,Nat.add_mod,Nat.mod_eq_zero_of_dvd hb,h.align,Nat.zero_add,Nat.zero_mod]

theorem Window.limit (h : Window u a w len) (v : u.Valid) : ptr u a+len ≤ 2^64 := by
  rw [ptr,Nat.add_assoc]
  exact (Nat.add_le_add_left h.room _).trans (v.bound _ h.slot)

theorem Window.limit_at (h : Window u a w len) (v : u.Valid) (lt : j < len) :
    ptr u a+j < 2^64 := by have := h.limit v; omega

theorem Window.less (h : Window u a w len) (v : u.Valid) :
    len < 2^64 := by
  have := h.limit v
  have := v.lower _ h.slot
  unfold ptr ptxHeapBase at *
  omega

theorem Window.word (h : Window u a w len) (lt : w ≤ len)
    {M : Mem} (x : Word.At M a.slot a.start w v) :
    Word.At (Bank.memory (u.save M)) a.slot a.start w v :=
  u.readBack h.slot (h.trim lt).room x

theorem Window.array (h : Window u a w len) (lt : w*n ≤ len)
    {M : Mem} {f : ℕ → ℕ} (x : a.holds M w n f) :
    a.holds (Bank.memory (u.save M)) w n f :=
  u.readArray h.slot (h.trim lt).room x

/-- Includes only the gap *between* consecutive rows, never an extra stride
after the final polynomial. -/
def extent (w n step rows : ℕ) := w*n*step*(rows-1)+w*n

theorem extent_one (w n t : ℕ) : extent w n t 1 = w*n := by simp [extent]

theorem extent_dense (w n y : ℕ) (hy : 0 < y) : extent w n 1 y = w*n*y := by
  rw [extent,Nat.mul_one,← Nat.mul_succ,show (y-1).succ = y by omega]

theorem within_extent (hy : i < y) (w n t : ℕ) :
    w*n*t*i+w*n ≤ extent w n t y :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (show i ≤ y-1 by omega)) _

theorem row_start (ht : 0 < t) : w*n ≤ w*n*t := Nat.le_mul_of_pos_right _ ht

theorem extent_distinct (ht : 0 < t)
    (x : inside (add a (w*n*t*i)) (w*n) l)
    (y : inside (add a (w*n*t*j)) (w*n) l) : i = j := by
  obtain ⟨p,hp,rfl⟩ := x
  obtain ⟨q,hq,eq⟩ := y
  have same := (Loc.heap.inj eq).2
  simp only [add,Nat.add_assoc,Nat.add_right_inj] at same
  exact (Coordinates.split_eq (hp.trans_le (row_start ht))
    (hq.trans_le (row_start ht)) same).1

theorem Window.poly (h : Window u a w (extent w n t y)) (hi : i < y) :
    Window u (add a (w*n*t*i)) w (w*n) :=
  h.offset (within_extent hi ..) (by simp only [Nat.mul_assoc]; exact dvd_mul_right ..)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
