import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Span
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttOps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Stages
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Format
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeTransform
import SigabaNeoStd.GPU.PTX.Block.Warps

/-! # One launch of a runtime batch of polynomial transforms -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


/-- The launch may start in the middle of a batch. The view stride is
measured in polynomials. The two coordinate axes select a row and a limb. -/
structure Plan where
  cfg : Shape
  addr : Addresses
  w : ℕ
  polys : ℕ
  step : ℕ
  offset : ℕ
  rows : ℕ
  inv : Bool
  limbs : List Launch.Limb

namespace Plan

variable (b : Plan)

abbrev n := b.cfg.n
def stride := b.w*b.n*b.step
abbrev count := 1*b.rows*b.limbs.length
abbrev Index := Fin b.count
abbrev Lanes := Threads b.count

def y (c : ℕ) := c%b.rows
def z (c : ℕ) := c/b.rows
def number (c : ℕ) := b.y c+b.offset
def limb (c : ℕ) := b.limbs.getD (b.z c) ⟨0,0,0,0⟩
def table (c : ℕ) := b.addr.key+b.cfg.roots (b.limb c).index b.inv
def src (c : ℕ) := b.stride*b.number c+(b.limb c).src
def dst (c : ℕ) := b.stride*b.number c+(b.limb c).dst

def packed := Launch.batch b.cfg b.addr b.w b.polys b.step b.inv b.limbs

def descriptor : Launch Shared :=
  ⟨.transform,(1,b.rows,b.limbs.length),(256,1,1),[b.packed,b.n,b.offset,b.inv.toNat],0⟩

abbrev call (heap : List Alloc) := b.descriptor.native heap
abbrev prog (heap : List Alloc) : Machine b.Lanes := (b.call heap).prog transform_kernel

structure Valid : Prop where
  cfg : b.cfg.Valid
  width : b.w = 4 ∨ b.w = 8
  step : b.stride < 2^64
  shape : 0 < b.rows ∧ b.rows ≤ 65535 ∧ b.limbs.length ≤ 16
  chunk : b.offset+b.rows ≤ b.polys
  polys : b.polys < 2^64

variable {b}

theorem Valid.pos (h : b.Valid) : 0 < b.n := by
  obtain ⟨d,_,hd⟩ := h.cfg.degree
  unfold n
  rw [hd]
  positivity

theorem Valid.size (h : b.Valid) : b.n ≤ 2^25 := h.cfg.n_le
theorem Valid.wpos (h : b.Valid) : 0 < b.w := by have := h.width; omega
theorem Valid.w64 (h : b.Valid) : 2^(8*b.w) ≤ 2^64 :=
  Nat.pow_le_pow_right (by decide) (by have := h.width; omega)

theorem Valid.powers (h : b.Valid) : b.n = 2^b.n.log2 := by
  obtain ⟨d,_,hd⟩ := h.cfg.degree
  unfold n
  rw [hd,Nat.log2_two_pow]

theorem Valid.z_lt (h : b.Valid) (c : b.Index) : b.z c < b.limbs.length := by
  rw [z,Nat.div_lt_iff_lt_mul h.shape.1,Nat.mul_comm]
  simpa [count] using c.isLt

theorem Valid.y_lt (h : b.Valid) (c : b.Index) : b.y c.val < b.rows :=
  Nat.mod_lt _ h.shape.1

theorem Valid.number_lt (h : b.Valid) (c : b.Index) : b.number c < b.polys := by
  have := h.y_lt c
  have := h.chunk
  unfold number
  omega

end Plan

/-- Logical data and memory views of the polynomial assigned to one CTA. -/
structure Job extends Row where
  input : Span
  output : Span
  rootsAt : Span

namespace Job

def source (d : Job) (b : Plan) := d.input.region b.w b.n
def dest (d : Job) (b : Plan) := d.output.region b.w b.n
def tables (d : Job) (b : Plan) := d.rootsAt.region 8 (2*b.n+2)
def readOnly (d : Job) (b : Plan) (l : Loc) := Word.Param l ∨ d.tables b l
def read (d : Job) (b : Plan) (l : Loc) := d.readOnly b l ∨ d.source b l
def image (d : Job) (b : Plan) (M : Mem) := d.output.paint M b.w b.n

structure Layout (d : Job) (b : Plan) (c : b.Index) (heap : List Alloc) : Prop where
  src : Region heap d.input.slot d.input.start b.w b.n (b.src c)
  dst : Region heap d.output.slot d.output.start b.w b.n (b.dst c)
  tw : Region heap d.rootsAt.slot d.rootsAt.start 8 (2*b.n+2) (b.table c)
  modulus : (b.limb c).p = d.p
  bound : d.p < 2^64

structure Data (d : Job) (b : Plan) (M : Mem) : Prop where
  src : d.input.holds M b.w b.n d.src
  tw : d.rootsAt.holds M 8 (2*b.n+2) d.roots

structure Private (d : Job) (b : Plan) : Prop where
  aliasing : ∀ i < b.n, ∀ j < b.n, ∀ l,
    d.output.cell b.w i l → d.input.cell b.w j l → i = j
  apart : ∀ l, d.dest b l → ¬d.tables b l

end Job

structure Separate (b : Plan) (d : ℕ → Job) : Prop where
  table : ∀ c k : b.Index, ∀ l, (d c).dest b l → ¬(d k).tables b l
  output : ∀ c k : b.Index, ∀ l, (d c).dest b l → (d k).dest b l → c = k
  input : ∀ c k : b.Index, ∀ i < b.n, ∀ j < b.n, ∀ l,
    (d c).output.cell b.w i l → (d k).input.cell b.w j l → c = k ∧ i = j

theorem ordinary : Ordinary transform_kernel := ⟨fun _ => rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
