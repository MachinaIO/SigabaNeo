import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Window
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PackedView

/-! # Strided, transposed and conjugated matrix operands -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


structure Operand where
  n : ℕ
  w : ℕ
  rows : ℕ
  cols : ℕ
  step : ℕ
  trans : Bool
  conj : Bool
  base : Span

namespace Operand

variable (a : Operand)

abbrev stride := a.w*a.n*a.step
abbrev len := extent a.w a.n a.step (a.rows*a.cols)
def row := if a.trans then a.stride else a.cols*a.stride
def col := if a.trans then a.rows*a.stride else a.stride
def index (r c : ℕ) := if a.trans then a.rows*c+r else a.cols*r+c
def column (i : ℕ) := if a.conj then a.n-1-i else i
def start (r c : ℕ) := a.stride*a.index r c
def offset (r c i : ℕ) := a.start r c+a.w*a.column i
def spot (r c i : ℕ) := add a.base (a.offset r c i)

def atCell (B : Bank) (r c i : ℕ) : Product.Entry :=
  let e := a.spot r c i
  ⟨e,Bank.word B e.slot e.start a.w⟩

def view (u : Buffers) (tag p : ℕ) : Product.View :=
  ⟨if a.conj then ptr u a.base+(a.n-1)*a.w else ptr u a.base,a.row,a.col,
    if a.conj then 2^64-a.w else a.w,a.w,tag,p⟩

theorem packed (u : Buffers) (tag p : ℕ) :
    (a.view u tag p).packed =
      Launch.view a.n a.w (ptr u a.base) a.rows a.cols tag p a.step a.trans a.conj := rfl

theorem pack_lt (u : Buffers) (tag p : ℕ) : (a.view u tag p).packed < 2^(8*48) := by
  rw [packed]
  exact Slice.view_lt ..

structure Valid (u : Buffers) : Prop where
  pool : u.Valid
  width : a.w = 4 ∨ a.w = 8
  nonzero : 0 < a.n
  step : 0 < a.step
  window : Window u a.base a.w a.len
  row : a.row < 2^64
  col : a.col < 2^64

variable {a} {u : Buffers} {r c i k tag p : ℕ} {B : Bank} {M : Mem}

theorem index_lt (hr : r < a.rows) (hc : c < a.cols) : a.index r c < a.rows*a.cols := by
  unfold index
  split
  · exact Coordinates.bound hr hc
  · rw [Nat.mul_comm a.rows]
    exact Coordinates.bound hc hr

theorem column_lt (hi : i < a.n) : a.column i < a.n := by unfold column; split <;> omega

theorem start_eq (a : Operand) (r c : ℕ) : a.row*r+a.col*c = a.start r c := by
  unfold row col start index
  split <;> ring

theorem offset_fit (hr : r < a.rows) (hc : c < a.cols) (hi : i < a.n) :
    a.offset r c i+a.w ≤ a.len := by
  have g := Nat.mul_le_mul_left a.w (column_lt hi)
  rw [Nat.mul_succ] at g
  exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left g _).trans
    (within_extent (index_lt hr hc) ..))

theorem spot_in (hr : r < a.rows) (hc : c < a.cols) (hi : i < a.n)
    {l : Loc} (x : (a.atCell B r c i).bytes a.w l) : inside a.base a.len l :=
  (inside.ofBytes (a:=a.spot r c i) x).offset (offset_fit hr hc hi)

private theorem backward {n w x base i : ℕ} (hw : w ≤ 2^64) (hi : i < n) :
    (x+(base+(n-1)*w)+(2^64-w)*i)%2^64 = (x+base+w*(n-1-i))%2^64 := by
  have pos : (n-1-i)+i = n-1 := by omega
  have e : x+(base+(n-1)*w)+(2^64-w)*i = x+base+w*(n-1-i)+i*2^64 := by
    conv_lhs => rw [← pos]
    conv_rhs => rhs; rw [← Nat.sub_add_cancel hw]
    ring
  rw [e,Nat.add_mul_mod_self_right]

namespace Valid

theorem div (h : a.Valid u) : a.w ∣ 16 := by rcases h.width with e|e <;> rw [e] <;> decide

theorem fit (h : a.Valid u) (hr : r < a.rows) (hc : c < a.cols) (hi : i < a.n) :
    Window u (a.spot r c i) a.w a.w :=
  h.window.offset (offset_fit hr hc hi)
    (dvd_add (by unfold start stride; simp only [Nat.mul_assoc]; exact dvd_mul_right ..)
      (dvd_mul_right ..))

theorem base_lt (h : a.Valid u) (tag p : ℕ) : (a.view u tag p).addr < 2^64 := by
  have pos := h.nonzero
  have hw : 0 < a.w := by have := h.width; omega
  have lt := Nat.mul_lt_mul_of_pos_left (show a.n-1 < a.n by omega) hw
  have g : a.w*a.n ≤ a.len := Nat.le_add_left ..
  have lim := h.window.limit h.pool
  simp only [view]
  split
  · rw [Nat.mul_comm (a.n-1)]; omega
  · have := Nat.mul_pos hw pos; omega

theorem bounds (h : a.Valid u) (tag : ℕ) (hp : p < 2^64) :
    let d := a.view u tag p
    d.addr < 2^64 ∧ d.row < 2^64 ∧ d.col < 2^64 ∧ d.inc < 2^64 ∧ d.p < 2^64 := by
  refine ⟨h.base_lt ..,h.row,h.col,?_,hp⟩
  simp only [view]
  have := h.width
  split <;> omega

theorem address (h : a.Valid u) (hr : r < a.rows) (hc : c < a.cols) (hi : i < a.n) :
    (a.view u tag p).ptr r c i = ptr u (a.spot r c i) := by
  have hw : 0 < a.w ∧ a.w ≤ 2^64 := by have := h.width; omega
  have lt := (h.fit hr hc hi).limit_at h.pool hw.1
  rw [Nat.add_zero] at lt
  conv_rhs => rw [← Nat.mod_eq_of_lt lt]
  have addr : ptr u (a.spot r c i) = (a.row*r+a.col*c)+ptr u a.base+a.w*a.column i := by
    rw [start_eq]
    unfold ptr spot offset add
    simp only
    omega
  rw [addr]
  simp only [Product.View.ptr,view,column]
  split
  · rw [show a.row*r+(ptr u a.base+(a.n-1)*a.w)+a.col*c =
        a.row*r+a.col*c+(ptr u a.base+(a.n-1)*a.w) by omega]
    exact backward hw.2 hi
  · congr 1
    omega

theorem placed (h : a.Valid u) (hr : r < a.rows) (hc : c < a.cols) (hi : i < a.n) :
    (a.atCell B r c i).placed (u.heap B) (a.view u tag p) r c i := by
  rw [Product.Entry.placed,h.address hr hc hi]
  exact (h.fit hr hc hi).region h.pool h.div (Nat.mul_one _).le

theorem present (h : a.Valid u) (eq : u.Initial B M) (r c i : ℕ) :
    (a.atCell B r c i).present M a.w := eq.word h.window.slot _ _

end Valid

end Operand

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
