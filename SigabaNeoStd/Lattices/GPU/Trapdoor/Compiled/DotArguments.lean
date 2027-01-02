import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partials
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotTree
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitStore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitInitLoop

/-! # Inputs and thread coordinates for a plane dot product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

abbrev count (s : Shape) := s.tiles*planes*1
abbrev Lanes (s : Shape) := CTA (count s)
variable {s : Shape}

def layer (s : Shape) (c : ℕ) := c/s.tiles%planes
def tile (s : Shape) (c : ℕ) := c%s.tiles
def cell (s : Shape) (c k : ℕ) := tile s c*256+k
def active (s : Shape) (c k : ℕ) := if cell s c k < s.cells then cell s c k else 0

def keep (s : Shape) (dst c : ℕ) : SymRegs :=
  [(6,u dst),(8,u (tile s c)),(14,262160),(32,u (layer s c))]

def input (s : Shape) (l : Loc) :=
  Word.Param l ∨ bytes 3 s.v (16*s.cells) l ∨ bytes 3 s.drawBytes (4*(s.stride*s.n)) l

def term (s : Shape) (v : ℕ → ℤ) (w : ℕ → ℕ) (c k : ℕ) :=
  let i := cell s c k
  if i < s.cells then v i*Recovery.centered (w (atIndex s i (layer s c))) else 0

structure Input (s : Shape) (src dst : ℕ) (heap : List Alloc) : Prop where
  vec : Region heap 3 s.v 16 s.cells (src+s.v)
  plane : Region heap 3 s.drawBytes 4 (s.stride*s.n) dst

theorem layer_lt (s : Shape) (c : ℕ) : layer s c < planes := Nat.mod_lt _ (by decide)
theorem tile_lt (h : s.Valid) (c : ℕ) : tile s c < s.tiles := Nat.mod_lt _ h.tiles_range.1

theorem cell_lt (h : s.Valid) (t : Lanes s) : cell s t.1 t.2 < 2^64 := by
  have := tile_lt h t.1
  have := h.tiles_range.2
  unfold cell
  omega

theorem number (h : s.Valid) (c : Fin (count s)) :
    s.tiles*layer s c+tile s c = c.val := by
  have lt : c.val/s.tiles < planes := (Nat.div_lt_iff_lt_mul h.tiles_range.1).mpr (by
    rw [Nat.mul_comm]; simpa only [count,Nat.mul_one] using c.isLt)
  rw [layer,tile,Nat.mod_eq_of_lt lt,Nat.add_comm,Nat.mod_add_div]

theorem count_eq (s : Shape) : count s = planes*s.tiles := by unfold count; ring

def descriptor (s : Shape) (src dst : ℕ) : Launch SampleOp :=
  Launch.grid1 .dot s.tiles [s.packed,src,dst] 256 planes

abbrev call (s : Shape) (src dst : ℕ) (heap : List Alloc) :=
  (descriptor s src dst).native heap

abbrev prog (s : Shape) (src dst : ℕ) (heap : List Alloc) : Machine (Lanes s) :=
  (call s src dst heap).prog dot_kernel

theorem ordinary : Ordinary dot_kernel := ⟨fun _ => rfl,rfl,rfl⟩

structure Args (s : Shape) (src dst : ℕ) (e : Env Reg Loc) (M : Mem) : Prop where
  src : Load e Word.Param M (.sp .param) 8 524288 src
  dst : Load e Word.Param M (.sp .param) 8 786432 dst
  width : Load e Word.Param M (.sp .param) 4 262160 s.width
  n : Load e Word.Param M (.sp .param) 4 262148 s.n
  stride : Load e Word.Param M (.sp .param) 8 262216 s.stride
  dim : Load e Word.Param M (.sp .param) 4 262164 s.dim
  count : Load e Word.Param M (.sp .param) 4 262152 s.count
  tiles : Load e Word.Param M (.sp .param) 8 262224 s.tiles

theorem arguments {src dst : ℕ} {heap : List Alloc} (h : s.Valid)
    (hs : src < 2^64) (hd : dst < 2^64) (u : Lanes s) :
    let P := prog s src dst heap
    Args s src dst (P.env u) P.init := by
  let P := prog s src dst heap
  have addr : (P.env u).locate (.sp .param) =
      (dot_kernel.vars 0).locate u.1 u.2 .param := rfl
  have h_width : s.width < 2^32 := by have := h.width_le; omega
  have h_n : s.n < 2^32 := by have := h.n_le; omega
  have h_dim : s.dim < 2^32 := h.dim
  have h_count : s.count < 2^32 := by have := h.towers; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=dot_kernel.params[1].name) (o:=0) (q:=src)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (by simpa using Nat.mod_eq_of_lt hs)
  · exact Word.param (name:=dot_kernel.params[2].name) (o:=0) (q:=dst)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=dot_kernel.params[0].name) (o:=16) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt h_width))
  · exact Word.param (name:=dot_kernel.params[0].name) (o:=4) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt h_n))
  · exact Word.param (name:=dot_kernel.params[0].name) (o:=72) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (ShapeFields.stride h)
  · exact Word.param (name:=dot_kernel.params[0].name) (o:=20) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h_dim))
  · exact Word.param (name:=dot_kernel.params[0].name) (o:=8) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 2).trans (Nat.mod_eq_of_lt h_count))
  · exact Word.param (name:=dot_kernel.params[0].name) (o:=80) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (tiles_field h)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
