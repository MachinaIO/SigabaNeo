import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixPlan

/-! # Address and value invariants for a block of matrix entries -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000


/-- A read of one scalar, including the actual location of the allocation. -/
structure Entry where
  spot : Span
  value : ℕ

namespace Entry

def bytes (x : Entry) (w : ℕ) := PtxSym.Block.bytes x.spot.slot x.spot.start w

def present (x : Entry) (M : Mem) (w : ℕ) :=
  Word.At M x.spot.slot x.spot.start w x.value

def placed (x : Entry) (heap : List Alloc) (v : View) (r c i : ℕ) :=
  Region heap x.spot.slot x.spot.start v.w 1 (v.ptr r c i)

end Entry

structure Job where
  l : View
  r : View
  o : View
  a : View
  x : ℕ → ℕ → Entry
  y : ℕ → ℕ → Entry
  extra : ℕ → Entry
  output : Span

namespace Job

variable (d : Job) (b : Plan)

abbrev p := d.o.p
def lhs (i : ℕ) (j : Fin b.inner) := (d.x i j).value
def rhs (i : ℕ) (j : Fin b.inner) := (d.y i j).value
def partialSum (i a : ℕ) := Dot.slice d.p (d.lhs b i) (d.rhs b i) a
def product (i : ℕ) := Dot.product d.p (d.lhs b i) (d.rhs b i)
def sum (i : ℕ) := if b.acc then Dot.addMod64 (d.product b i) (d.extra i).value d.p else d.product b i
def result (i : ℕ) := d.sum b i%2^(8*d.o.w)

def reads (c : b.Index) (l : Loc) :=
  ∃ i < b.extent c, (∃ j < b.inner, (d.x i j).bytes d.l.w l ∨ (d.y i j).bytes d.r.w l) ∨
    (b.acc = true ∧ (d.extra i).bytes d.a.w l)
def input (c : b.Index) (l : Loc) := Word.Param l ∨ d.reads b c l
def dest (c : b.Index) := d.output.region d.o.w (b.extent c)

structure Layout (c : b.Index) (heap : List Alloc) : Prop where
  left : d.l.Encoded b.left (b.z c)
  right : d.r.Encoded b.right (b.z c)
  dst : d.o.Encoded b.dst (b.z c)
  extra : b.acc = true → d.a.Encoded b.extra (b.z c)
  pos : 0 < d.p
  reciprocal : Slice b.mu (16*b.z c) 16 (Barrett.reciprocal d.p)
  x : ∀ i < b.extent c, ∀ j < b.inner,
    (d.x i j).placed heap d.l (b.row c) j (b.coeff c i)
  y : ∀ i < b.extent c, ∀ j < b.inner,
    (d.y i j).placed heap d.r j (b.col c) (b.coeff c i)
  addend : b.acc = true → ∀ i < b.extent c,
    (d.extra i).placed heap d.a (b.row c) (b.col c) (b.coeff c i)
  step : d.o.inc = d.o.w
  target : Region heap d.output.slot d.output.start d.o.w (b.extent c)
    (d.o.ptr (b.row c) (b.col c) (b.start c))

structure Data (c : b.Index) (M : Mem) : Prop where
  x : ∀ i < b.extent c, ∀ j < b.inner, (d.x i j).present M d.l.w
  y : ∀ i < b.extent c, ∀ j < b.inner, (d.y i j).present M d.r.w
  addend : b.acc = true → ∀ i < b.extent c, (d.extra i).present M d.a.w

end Job

structure Setup (b : Plan) (d : Job) (heap : List Alloc) (c : b.Index) : Prop where
  valid : b.Valid
  placed : Placed heap
  adm : (b.call heap).Admits raw_matrix_mul_kernel
  layout : d.Layout b c heap
  data : d.Data b c (b.prog heap).init

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

theorem Setup.bound (u : Setup b d heap c) : d.p < 2^64 := u.layout.dst.bounds.2.2.2.2

theorem Job.allow (l : Loc) (h : Word.Param l) : d.input b c l := .inl h

theorem Job.result_lt (d : Job) (b : Plan) (i : ℕ) : d.result b i < 2^(8*d.o.w) :=
  Nat.mod_lt _ (by positivity)

theorem Job.read_heap {l : Loc} (h : d.reads b c l) : ∃ k i, l = .heap k i := by
  rcases h with ⟨_,_,⟨_,_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩|⟨_,_,_,rfl⟩⟩ <;> exact ⟨_,_,rfl⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
