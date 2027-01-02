import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Window
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Chunks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePlan

/-! # Polynomial views for the transform kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Transform

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


theorem table_end {s : Shape} {idx : ℕ} (h : idx < s.count+2) (dir : Bool) :
    s.roots idx dir + 8*(2*s.n+2) ≤ s.row := by
  have lt : 2*idx+dir.toNat+1 ≤ 2*(s.count+2) := by cases dir <;> simp <;> omega
  have le := Nat.mul_le_mul_right s.rootsSize lt
  rw [Nat.succ_mul] at le
  rw [Nat.mul_comm 8]
  exact le

theorem row_bytes (s : Shape) : s.row ≤ s.keyBytes := by
  unfold Shape.keyBytes Shape.bound
  omega

theorem Setup.roots {s : Shape} {m : Role} {u : Buffers} {idx : ℕ} {B : Bank}
    (h : Setup s m u) (lt : idx < s.count+2) (dir : Bool) :
    Region (u.heap B) m.keySlot (s.roots idx dir) 8 (2*s.n+2)
      ((u.addresses m).key+s.roots idx dir) := by
  refine h.keyRegion ?_ (by decide) ((table_end lt dir).trans (row_bytes s))
  unfold Shape.roots Shape.rootsSize
  rw [← Nat.mul_assoc,Nat.mul_mod_left]

/-- A row is either in place or copied between two nonoverlapping planes.
The public transform has one interleaved limb. Both of the signed transform
kernels also accept a single limb and an offset into the twiddle tables. -/
structure Fourier where
  s : Shape
  role : Role
  forward : Bool
  w : ℕ
  rows : ℕ
  step : ℕ
  count : ℕ
  tag : ℕ → ℕ
  modulus : ℕ → ℕ
  src : ℕ → Span
  dst : ℕ → Span

namespace Fourier

variable (q : Fourier)
abbrev n := q.s.n
abbrev stride := q.w*q.n*q.step
abbrev len := extent q.w q.n q.step q.rows
abbrev inv := !q.forward
def table (i : ℕ) : Span := ⟨q.role.keySlot,q.s.roots (q.tag i) q.inv⟩

def limb (u : Buffers) (i : ℕ) : Launch.Limb :=
  ⟨ptr u (q.src i),ptr u (q.dst i),q.tag i,q.modulus i⟩

def limbs (u : Buffers) := (List.range q.count).map (q.limb u)

def plan (u : Buffers) (offset rows : ℕ) : Ntt.Plan :=
  ⟨q.s,u.addresses q.role,q.w,q.rows,q.step,offset,rows,q.inv,q.limbs u⟩

def calls {κ : Type} (u : Buffers) (f : Shared → κ) :=
  Launch.transform q.s (u.addresses q.role) f q.forward q.w q.rows q.step (q.limbs u)

def tiled := q.w = 4 ∧ 128 ≤ q.n ∧ q.n ≤ 4096
instance : Decidable q.tiled := by unfold tiled; infer_instance

def descriptor (u : Buffers) (i r : ℕ) : Launch Shared :=
  if q.tiled then (q.plan u i r).blocked q.inv else (q.plan u i r).descriptor

def source (z l : ℕ) := add (q.src z) (q.stride*l)
def target (z l : ℕ) := add (q.dst z) (q.stride*l)
def job (i r : ℕ) (B : Bank) (c : ℕ) : Ntt.Job :=
  let z := c/r
  let index := c%r+i
  let a := q.source z index
  let d := q.target z index
  let t := q.table z
  ⟨⟨Bank.array B a.slot a.start q.w,Bank.array B t.slot t.start 8,q.modulus z⟩,a,d,t⟩

def compute (d : Ntt.Job) : ℕ → ℕ :=
  if q.tiled then Tile.result d.toRow q.n q.inv else d.result q.w q.n q.inv

def image (i r : ℕ) (B : Bank) :=
  Word.scatter (Bank.memory B) (1*r*q.count) fun c =>
    let d := q.job i r B c
    d.output.edits q.w q.n (q.compute d)

def execute (u : Buffers) (i r : ℕ) (B : Bank) := u.save (q.image i r B)
def apply (u : Buffers) := splitRows q.rows (q.execute u)

structure Valid (u : Buffers) : Prop where
  setup : Setup q.s q.role u
  width : q.w = 4 ∨ q.w = 8
  batch : 0 < q.count ∧ q.count ≤ 16
  step : 0 < q.step
  stride : q.stride < 2^64
  rows : q.rows < 2^64
  tag : ∀ i < q.count, q.tag i < q.s.count+2
  bound : ∀ i < q.count, q.modulus i < 2^64
  src : ∀ i < q.count, Window u (q.src i) q.w q.len
  dst : ∀ i < q.count, Window u (q.dst i) q.w q.len
  key : ∀ i < q.count, (q.dst i).slot ≠ q.role.keySlot ∨ q.s.row ≤ (q.dst i).start
  allowed : ∀ i < q.count, isWritableAllocIdx 1 (q.dst i).slot = true
  different : ∀ i < q.count, ∀ j < q.count, i ≠ j →
    apart (q.dst i) q.len (q.dst j) q.len
  aliasing : ∀ i < q.count, ∀ j < q.count,
    (i = j ∧ q.dst i = q.src j) ∨ apart (q.dst i) q.len (q.src j) q.len

variable {q} {u : Buffers} {i r c z : ℕ} {B : Bank}

@[simp] theorem limbs_length (q : Fourier) (u : Buffers) : (q.limbs u).length = q.count := by
  simp [limbs]

theorem labels (q : Fourier) (u : Buffers) {κ : Type} (f : Shared → κ) :
    (q.calls u id).map (reindex f) = q.calls u f := by
  simp only [calls,Launch.transform,Launch.chunks,List.map_map,Function.comp_def]
  congr 1
  funext j
  split <;> rfl

theorem records (q : Fourier) (u : Buffers) :
    Launch.chunks q.rows (q.descriptor u) = q.calls u id := by
  simp only [calls,Launch.transform,Launch.chunks]
  congr 1
  funext j
  by_cases h : q.tiled
  · rw [descriptor,ite_eq_left h]
    unfold tiled n at h
    rw [ite_eq_left h]
    cases hf : q.forward <;>
      simp only [Ntt.Plan.blocked,Ntt.Plan.packed,plan,inv,hf,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,id]
  · rw [descriptor,ite_eq_right h]
    unfold tiled n at h
    rw [ite_eq_right h]
    rfl

structure Part (q : Fourier) (u : Buffers) (i r : ℕ) : Prop extends q.Valid u where
  range : i+r ≤ q.rows
  count : 0 < r ∧ r ≤ 65535

namespace Part

theorem valid (h : q.Part u i r) : (q.plan u i r).Valid :=
  ⟨h.setup.shape,h.width,h.stride,⟨h.count.1,h.count.2,by simpa [plan] using h.batch.2⟩,
    h.range,h.rows⟩

theorem block (h : q.Part u i r) (ht : q.tiled) : (q.plan u i r).Tiled q.inv :=
  ⟨h.valid,ht.1,ht.2.1,ht.2.2,rfl⟩

theorem zlt (h : q.Part u i r) (c : (q.plan u i r).Index) : c.val/r < q.count := by
  simpa only [Ntt.Plan.z,plan,limbs_length] using h.valid.z_lt c

theorem lookup (h : q.Part u i r) (c : (q.plan u i r).Index) :
    (q.plan u i r).limb c = q.limb u (c.val/r) := by
  simp only [Ntt.Plan.limb,Ntt.Plan.z,plan,limbs,List.getD,List.getElem?_map,
    List.getElem?_range (h.zlt c),Option.map_some,Option.getD_some]

theorem layout (h : q.Part u i r) (c : (q.plan u i r).Index) :
    (q.job i r B c).Layout (q.plan u i r) c (u.heap B) := by
  have div : q.w ∣ 16 := by rcases h.width with e|e <;> rw [e] <;> decide
  have hz := h.zlt c
  have hl : c.val%r+i < q.rows := h.valid.number_lt c
  have reg {a : Span} (w : Window u a q.w q.len) :
      Region (u.heap B) a.slot (a.start+q.stride*(c.val%r+i)) q.w q.n
        (q.stride*(c.val%r+i)+ptr u a) := by
    have e := (w.poly hl).region (B:=B) (n:=q.n) h.setup.valid div le_rfl
    rwa [show q.stride*(c.val%r+i)+ptr u a = ptr u (add a (q.stride*(c.val%r+i)))
      by simp only [ptr,add]; omega]
  constructor
  · rw [Ntt.Plan.src,h.lookup]
    exact reg (h.src _ hz)
  · rw [Ntt.Plan.dst,h.lookup]
    exact reg (h.dst _ hz)
  · rw [Ntt.Plan.table,h.lookup]
    exact h.setup.roots (h.tag _ hz) q.inv
  · rw [h.lookup]; rfl
  · exact h.bound _ hz

theorem data (h : q.Part u i r) {M : Mem} (a : u.Initial B M)
    (c : (q.plan u i r).Index) : (q.job i r B c).Data (q.plan u i r) M :=
  ⟨a.array (h.src _ (h.zlt c)).slot _ _ _,a.array (Setup.keySlot _) _ _ _⟩

end Part
end Fourier

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
