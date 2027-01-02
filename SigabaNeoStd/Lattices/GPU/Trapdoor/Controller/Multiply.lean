import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Operand
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Chunks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Matrix

/-! # Matrix batches and their logical coefficient products -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


/-- Public products use one interleaved 64-bit limb. The signed products
use one or two contiguous 32-bit limbs, optionally adding a third operand. -/
structure Multiply where
  n : ℕ
  w : ℕ
  rows : ℕ
  inner : ℕ
  cols : ℕ
  count : ℕ
  tag : ℕ → ℕ
  p : ℕ → ℕ
  mu : ℕ
  left : ℕ → Span
  right : ℕ → Span
  dst : ℕ → Span
  extra : Option (ℕ → Span)
  stepR : ℕ := 1
  stepD : ℕ := 1
  trL : Bool := false
  trR : Bool := false
  conj : Bool := false

namespace Multiply

variable (q : Multiply)

abbrev acc := q.extra.isSome
abbrev outLen := extent q.w q.n q.stepD (q.rows*q.cols)
abbrev stride := q.w*q.n*q.stepD

def x (z : ℕ) : Operand := ⟨q.n,q.w,q.rows,q.inner,1,q.trL,q.conj,q.left z⟩
def y (z : ℕ) : Operand := ⟨q.n,q.w,q.inner,q.cols,q.stepR,q.trR,false,q.right z⟩
def out (z : ℕ) : Operand := ⟨q.n,q.w,q.rows,q.cols,q.stepD,false,false,q.dst z⟩
def plus (z : ℕ) : Operand := ⟨q.n,q.w,q.rows,q.cols,1,false,false,(q.extra.getD q.dst) z⟩

def array (u : Buffers) (f : ℕ → Operand) :=
  Launch.views ((List.range q.count).map fun z => ((f z).view u (q.tag z) (q.p z)).packed)

def plan (u : Buffers) (i r : ℕ) : Product.Plan :=
  ⟨q.rows,q.inner,q.cols,q.n,i,r,q.count,
    q.array u q.x,q.array u q.y,q.array u q.out,if q.acc then q.array u q.plus else 0,
    q.acc,q.mu⟩

def output (z poly start : ℕ) :=
  add (add (q.dst z) (q.stride*poly)) (q.w*start)

def job (u : Buffers) (i r : ℕ) (B : Bank) (c : ℕ) : Product.Job :=
  let b := q.plan u i r
  let z := b.z c
  let v := fun a : Operand => a.view u (q.tag z) (q.p z)
  ⟨v (q.x z),v (q.y z),v (q.out z),v (q.plus z),
    fun k j => (q.x z).atCell B (b.row c) j (b.coeff c k),
    fun k j => (q.y z).atCell B j (b.col c) (b.coeff c k),
    fun k => (q.plus z).atCell B (b.row c) (b.col c) (b.coeff c k),
    q.output z (b.poly c) (b.start c)⟩

def image (u : Buffers) (i r : ℕ) (B : Bank) :=
  let b := q.plan u i r
  Word.scatter (Bank.memory B) b.blocks fun c =>
    let d := q.job u i r B c
    d.output.edits q.w (b.extent c) (d.result b)

def execute (u : Buffers) (i r : ℕ) (B : Bank) := u.save (q.image u i r B)
def apply (u : Buffers) := splitRows (q.rows*q.cols) (q.execute u)

structure Valid (u : Buffers) : Prop where
  pool : u.Valid
  rows : q.rows < 2^32
  inner : 0 < q.inner ∧ q.inner < 2^32
  cols : 0 < q.cols ∧ q.cols < 2^32
  n : 0 < q.n ∧ q.n < 2^32
  count : q.count ≤ 16
  bounds : ∀ z < q.count, 0 < q.p z ∧ q.p z < 2^64
  reciprocal : ∀ z < q.count, Slice q.mu (16*z) 16 (Barrett.reciprocal (q.p z))
  lhs : ∀ z < q.count, (q.x z).Valid u
  rhs : ∀ z < q.count, (q.y z).Valid u
  dst : ∀ z < q.count, (q.out z).Valid u
  extra : q.acc = true → ∀ z < q.count, (q.plus z).Valid u
  allowed : ∀ z < q.count, isWritableAllocIdx 1 (q.dst z).slot = true
  distinct : ∀ z < q.count, ∀ t < q.count, z ≠ t →
    apart (q.dst z) q.outLen (q.dst t) q.outLen
  separate : ∀ z < q.count, ∀ t < q.count,
    apart (q.dst z) q.outLen (q.left t) (q.x t).len ∧
    apart (q.dst z) q.outLen (q.right t) (q.y t).len ∧
    (q.acc = true → apart (q.dst z) q.outLen (q.plus t).base (q.plus t).len)

structure Part (q : Multiply) (u : Buffers) (i r : ℕ) : Prop extends q.Valid u where
  range : i+r ≤ q.rows*q.cols
  chunk : 0 < r ∧ r ≤ 65535

variable {q} {u : Buffers} {i r z j : ℕ} {B : Bank} {M : Mem}

theorem Valid.encoded {f : ℕ → Operand} (h : q.Valid u) (hz : z < q.count)
    (ok : (f z).Valid u) :
    ((f z).view u (q.tag z) (q.p z)).Encoded (q.array u f) z := by
  refine ⟨?_,ok.width,ok.bounds _ (h.bounds _ hz).2⟩
  have e := Slice.packed 48 ((List.range q.count).map
    fun t => ((f t).view u (q.tag t) (q.p t)).packed) z
  simp only [List.getD,List.getElem?_map,List.getElem?_range hz,Option.map_some,Option.getD_some,
    Nat.mod_eq_of_lt (Operand.pack_lt ..)] at e
  exact e

namespace Part

theorem valid (h : q.Part u i r) : (q.plan u i r).Valid :=
  ⟨⟨h.rows,h.inner.2⟩,⟨h.cols.2,h.cols.1,h.inner.1⟩,h.n,⟨h.chunk.1,h.chunk.2,h.count⟩,h.range⟩

theorem zlt (h : q.Part u i r) (c : (q.plan u i r).Index) :
    (q.plan u i r).z c < q.count := by
  have v := h.valid
  exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos v.tiles_pos v.parts.1)).mpr
    (c.isLt.trans_eq (Nat.mul_comm _ _))

theorem start_lt (h : q.Part u i r) (c : (q.plan u i r).Index) :
    (q.plan u i r).start c < q.n := by
  let b := q.plan u i r
  have x : b.x c < (q.n+63)/64 := Nat.mod_lt _ h.valid.tiles_pos
  change 64*b.x c < q.n
  omega

theorem coeff_lt (c : (q.plan u i r).Index) (hj : j < (q.plan u i r).extent c) :
    (q.plan u i r).coeff c j < q.n := by
  let b := q.plan u i r
  change j < min 64 (q.n-b.start c) at hj
  change b.start c+j < q.n
  omega

theorem index_eq (q : Multiply) (u : Buffers) (i r c z : ℕ) :
    let b := q.plan u i r
    (q.out z).index (b.row c) (b.col c) = b.poly c :=
  Nat.div_add_mod _ _

theorem output_eq (q : Multiply) (u : Buffers) (i r c : ℕ) (B : Bank) :
    let b := q.plan u i r
    (q.job u i r B c).output = (q.out (b.z c)).spot (b.row c) (b.col c) (b.start c) := by
  let b := q.plan u i r
  change q.output (b.z c) (b.poly c) (b.start c) =
    add (q.out (b.z c)).base ((q.out (b.z c)).stride*
      ((q.out (b.z c)).index (b.row c) (b.col c)) + q.w*b.start c)
  rw [index_eq]
  simp only [output,add,out,Operand.stride,stride,b,Nat.add_assoc]

theorem window (h : q.Part u i r) (c : (q.plan u i r).Index) :
    Window u (q.job u i r B c).output q.w (q.w*(q.plan u i r).extent c) := by
  let b := q.plan u i r
  have v : Window u (q.dst (b.z c)) q.w q.outLen := (h.dst _ (h.zlt c)).window
  refine (v.poly (h.valid.poly_lt c)).offset ?_ (dvd_mul_right ..)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (show b.start c+b.extent c ≤ q.n by
    have a : b.start c < q.n := h.start_lt c
    change b.start c + min 64 (q.n-b.start c) ≤ q.n
    omega)

theorem layout (h : q.Part u i r) (c : (q.plan u i r).Index) :
    (q.job u i r B c).Layout (q.plan u i r) c (u.heap B) := by
  let b := q.plan u i r
  have z := h.zlt c
  have row : b.row c < q.rows := h.valid.row_lt c
  have col : b.col c < q.cols := h.valid.col_lt c
  refine ⟨h.encoded (f:=q.x) z (h.lhs _ z),h.encoded (f:=q.y) z (h.rhs _ z),
    h.encoded (f:=q.out) z (h.dst _ z),?_,(h.bounds _ z).1,h.reciprocal _ z,?_,?_,?_,rfl,?_⟩
  · intro e
    have a : q.acc = true := e
    have eq : b.extra = q.array u q.plus := ite_eq_left a
    change ((q.plus (b.z c)).view u _ _).Encoded b.extra _
    rw [eq]
    exact h.encoded (f:=q.plus) z (h.extra a _ z)
  · intro j hj t ht
    exact (h.lhs _ z).placed row ht (coeff_lt c hj)
  · intro j hj t ht
    exact (h.rhs _ z).placed ht col (coeff_lt c hj)
  · intro a j hj
    exact (h.extra a _ z).placed row col (coeff_lt c hj)
  · have g := h.dst _ z
    have e := g.address (tag:=q.tag (b.z c)) (p:=q.p (b.z c)) row col (h.start_lt c)
    rw [← output_eq q u i r c B] at e
    exact e.symm ▸ (h.window (B:=B) c).region h.pool g.div le_rfl

theorem data (h : q.Part u i r) (a : u.Initial B M) (c : (q.plan u i r).Index) :
    (q.job u i r B c).Data (q.plan u i r) c M :=
  ⟨fun _ _ _ _ => (h.lhs _ (h.zlt c)).present a _ _ _,
   fun _ _ _ _ => (h.rhs _ (h.zlt c)).present a _ _ _,
   fun acc _ _ => (h.extra acc _ (h.zlt c)).present a _ _ _⟩

end Part
end Multiply

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
