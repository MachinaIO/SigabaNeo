import SigabaNeoStd.Lattices.GPU.Circuit.Reduction
import SigabaNeoStd.Lattices.GPU.Run.Switching.Bounds
import SigabaNeoStd.Lattices.GPU.Circuit.RuntimeTable

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {C : Context}

variable {m : Mode} {p : Param m} {r : C.Input} {i j c : ℕ}


/-!
A single circuit generator supports public and dynamic tables.
When sharing an intermediate value, the table bus is made available
to the continuation. A fixed table consumes no input wires.
-/

inductive Tables (C : Context) where
  | fixed (t : Values)
  | port {n : ℕ} (divisors : ℕ) (t : Word C n)

namespace Tables

def read : Tables C → Wires C
  | .fixed t => fun i => .lit (t i)
  | .port k t => RuntimeTable.wire 49168 k t.atWord

def Agrees (t : Tables C) (p : Param m) (r : C.Input) : Prop :=
  ∀ i, (t.read i).value r = p.table i

def width : Tables C → ℕ
  | .fixed _ => 0
  | @port _ n _ _ => n

def bus (t : Tables C) : Word C t.width :=
  match t with
  | .fixed _ => .constant 0 0
  | .port _ a => a

def move {D : Context} (t : Tables C) : Word D t.width → Tables D :=
  match t with
  | .fixed v => fun _ => .fixed v
  | .port k _ => fun a => .port k a

variable {t : Tables C} {a b u : ℕ}

theorem Agrees.move {D : Context} {s : D.Input} {y : Word D t.width}
    (ht : t.Agrees p r) (h : y.bits s = t.bus.bits r) : (t.move y).Agrees p s := by
  cases t with
  | fixed v =>
    intro i
    have e := ht i
    simp only [read,Word.value_lit] at e
    exact (Word.value_lit (v i) _).trans e
  | port k x =>
    intro i
    have e := ht i
    change y.bits s = x.bits r at h
    simp only [Tables.move,read,RuntimeTable.eval,Word.value_atWord,h] at e ⊢
    exact e

def keep (t : Tables C) (x : Word C a)
    (f : {D : Context} → Tables D → Word D a → Word D u) :=
  x.share t.bus fun w y => f (t.move y) w

theorem keep_bits {x : Word C a} {f : {D : Context} → Tables D → Word D a → Word D u}
    {pred : BitVec u → Prop} (ht : t.Agrees p r)
    (h : ∀ {D : Context} (v : Tables D) (w : Word D a) (s : D.Input),
      v.Agrees p s → x.bits r = w.bits s → pred ((f v w).bits s)) :
    pred ((t.keep x f).bits r) := by
  rw [keep,Word.bits_share]
  exact h (t.move (Word.second C a t.width)) (Word.first C a t.width) ((x.bits r,t.bus.bits r),r)
    (ht.move rfl) rfl

def limb (t : Tables C) (j i : ℕ) := t.read (49168*j+i)
def q (t : Tables C) (j : ℕ) := t.limb j 0
def roots (t : Tables C) (inv : Bool) (j : ℕ) : Roots (U64 C) :=
  ⟨t.q j,fun i => t.limb j (twBase inv+i),fun i => t.limb j (twBase inv+4096+i)⟩

theorem Agrees.limb (ht : t.Agrees p r) (j i : ℕ) :
    (t.limb j i).value r = p.limb j i := ht _
theorem Agrees.q (ht : t.Agrees p r) (j : ℕ) : (t.q j).value r = p.q j := ht _

end Tables

end SigabaNeo.Lattices.GPU.Switching
