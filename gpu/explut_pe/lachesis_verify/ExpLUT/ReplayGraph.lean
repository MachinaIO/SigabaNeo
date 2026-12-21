import ExpLUT.Replay

/-! Serialized lane schedules over a stable list of allocations. A wait keeps
only heap locations. The next launch sees fresh arguments and local storage.
This is a synchronized replay model, with no claim about racy interleavings. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay

namespace Replay

def heapOnly (m : Bytes) : Bytes := m.filter fun l _ => l matches .heap ..

structure Batch where
  kernel : KDecoded
  args : List Nat
  grid : Nat
  dim : Nat
  order : List Nat
  fuel : Nat

def Batch.launch (b : Batch) (heap : List Alloc) : KLaunch :=
  { grid := (b.grid,1,1), block := (b.dim,1,1), args := b.args, allocs := heap, dyn := 0 }

def Batch.env (b : Batch) (heap : List Alloc) (i : Nat) :=
  (b.launch heap).env b.kernel (i/b.dim) (i%b.dim)

def Batch.init (b : Batch) (heap : List Alloc) := (b.launch heap).init b.kernel

def serial (b : Batch) (heap : List Alloc) : List Nat → Bytes → Except (Nat × Nat) Bytes
  | [], m => .ok (heapOnly m)
  | i :: is, m =>
    if i < b.grid*b.dim then
      match lane (b.env heap i) (b.init heap) b.fuel m with
      | .error pc => .error (i,pc)
      | .ok r => serial b heap is r.bytes
    else .error (i,0)

def schedule (heap : List Alloc) : List Batch → Bytes → Except (Nat × Nat) Bytes
  | [], m => .ok m
  | b :: bs, m =>
    match serial b heap b.order m with
    | .ok n => schedule heap bs n
    | .error x => .error x

/-- Each witness includes a real exit, the register path and all memory
events. No numeric load choices are supplied by the next lane. -/
inductive Published (b : Batch) (heap : List Alloc) : List Nat → Bytes → Bytes → Prop
  | wait (m) : Published b heap [] m (heapOnly m)
  | next {i is m n r} : i < b.grid*b.dim →
      Complete (b.env heap i) (b.init heap) (b.env heap i).start m r →
      Published b heap is r.bytes n → Published b heap (i :: is) m n

inductive History (heap : List Alloc) : List Batch → Bytes → Bytes → Prop
  | nil (m) : History heap [] m m
  | cons {b bs m n p} : Published b heap b.order m n →
      History heap bs n p → History heap (b :: bs) m p

end Replay

theorem replay_append (heap : List Alloc) (xs ys : List Batch) (m : Bytes) :
    schedule heap (xs ++ ys) m = (schedule heap xs m).bind (schedule heap ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,schedule]
    split
    · apply ih
    · rfl

theorem replay_publish {b heap is m n} (h : serial b heap is m = .ok n) :
    Published b heap is m n := by
  induction is generalizing m with
  | nil =>
    rw [serial] at h
    cases h
    exact .wait _
  | cons i is ih =>
    rw [serial] at h
    split at h
    next hi =>
      split at h
      · contradiction
      next r hr => exact .next hi (replay_lane hr) (ih h)
    · contradiction

theorem replay_schedule {heap bs m n} (h : schedule heap bs m = .ok n) :
    History heap bs m n := by
  induction bs generalizing m with
  | nil =>
    rw [schedule] at h
    cases h
    exact .nil _
  | cons b bs ih =>
    rw [schedule] at h
    split at h
    next n hn => exact .cons (replay_publish hn) (ih h)
    · contradiction

/-- A published byte overrides any initial value the next launch assigns
to the allocation, including leftover contents. -/
theorem replay_transfer (init : Loc → Val) {m : Bytes} {k j : Nat} {x : Fin 256}
    (written : m[Loc.heap k j]? = some x) :
    getByte init (heapOnly m) (.heap k j) = some x.val := by
  simp [getByte,heapOnly,Std.HashMap.getElem?_filter,Std.HashMap.getKey_eq,written]
  rfl

theorem replay_fresh (init : Loc → Val) (m : Bytes) (v : String)
    (place : Option (Nat × Option Nat)) (j : Nat) :
    getByte init (heapOnly m) (.byte v place j) = getByte init {} (.byte v place j) := by
  simp [getByte,heapOnly,Std.HashMap.getElem?_filter,Std.HashMap.getKey_eq]

#print axioms replay_append
#print axioms replay_publish
#print axioms replay_schedule
#print axioms replay_transfer
#print axioms replay_fresh
end ExpLUT
