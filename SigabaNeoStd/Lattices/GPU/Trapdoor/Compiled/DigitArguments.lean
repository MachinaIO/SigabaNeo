import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeInitDigits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeAdvance
import SigabaNeoStd.GPU.PTX.Block.PairWords
import SigabaNeoStd.GPU.PTX.Block.Cuts

/-! # Runtime arguments for the two plane grids -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {s : Shape}

theorem stride_pos (h : s.Valid) : 0 < s.stride*s.n :=
  lt_of_le_of_lt (Nat.zero_le _) (at_lt h h.cells_range.1 (by decide : 0 < planes))

theorem Output.ptr_lt {heap : List Alloc} {dst : ℕ} (r : Output s dst heap)
    (placed : Placed heap) (h : s.Valid) : dst < 2^64 := by
  have := r.lo.lt placed (by decide) (stride_pos h)
  omega

def signedPair (M : Mem) (k b : ℕ) (v : ℤ) : Prop :=
  Word.At M k b 8 (ofInt 64 v) ∧ Word.At M k (b+8) 8 (ofInt 64 (v/2^64))

def image (s : Shape) (M : Mem) (v : ℕ → ℤ) : Prop :=
  ∀ i < s.cells, signedPair M 3 (s.v+16*i) (v i)

def aligned (x : ℕ) := (x &&& 18446744073709551600)%2^64

theorem aligned_eq (x : ℕ) : aligned x = (x%2^64)/16*16 := by
  have hi : (x &&& 18446744073709551600) >>> 4 = (x >>> 4)%2^60 := by
    rw [Nat.shiftRight_and_distrib,show 18446744073709551600 >>> 4 = 2^60-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have lo : (x &&& 18446744073709551600)%2^4 = 0 := by
    rw [Nat.and_mod_two_pow,show 18446744073709551600%2^4 = 0 by decide,Nat.and_zero]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at hi
  unfold aligned
  omega

def imageBase (s : Shape) (src : ℕ) :=
  let a := ((s.count+s.dim)%2^64*extend s.n)%2^64
  (aligned (((a <<< 3)%2^64+15)%2^64)+src)%2^64

theorem imageBase_eq {src : ℕ} (h : s.Valid) (lt : src+s.v < 2^64) :
    imageBase s src = src+s.v := by
  have e : (s.count+s.dim)*s.n = s.coords+s.count*s.n := by unfold Shape.coords; ring
  have small := h.workSize
  have fit : 8*(s.coords+s.count*s.n)+15 < 2^64 := by omega
  rw [imageBase,aligned_eq,extend_eq (by have := h.n_le; omega),Nat.shiftLeft_eq]
  simp only [Nat.mod_mod,Nat.mod_add_mod,Nat.mod_mul_mod]
  rw [e,show (s.coords+s.count*s.n)*2^3 = 8*(s.coords+s.count*s.n) by ring,
    Nat.mod_eq_of_lt fit,Nat.add_comm _ src]
  exact Nat.mod_eq_of_lt lt

namespace Init

def descriptor (s : Shape) (src dst : ℕ) : Launch SampleOp :=
  Launch.grid1 .init s.tiles [s.packed,src,dst]

abbrev call (s : Shape) (src dst : ℕ) (heap : List Alloc) :=
  (descriptor s src dst).native heap

abbrev prog (s : Shape) (src dst : ℕ) (heap : List Alloc) : Machine (Cell.Threads s) :=
  (call s src dst heap).prog init_digits_kernel

theorem ordinary : Ordinary init_digits_kernel := ⟨fun _ => rfl,rfl,rfl⟩

structure Args (s : Shape) (src dst : ℕ) (e : Env Reg Loc) (M : Mem) : Prop where
  src : Load e Word.Param M (.sp .param) 8 524288 src
  dst : Load e Word.Param M (.sp .param) 8 786432 dst
  width : Load e Word.Param M (.sp .param) 4 262160 s.width
  n : Load e Word.Param M (.sp .param) 4 262148 s.n
  stride : Load e Word.Param M (.sp .param) 8 262216 s.stride
  dim : Load e Word.Param M (.sp .param) 4 262164 s.dim
  count : Load e Word.Param M (.sp .param) 4 262152 s.count
  scale : Load e Word.Param M (.sp .param) 4 262168 s.scale

theorem arguments {src dst : ℕ} {heap : List Alloc} (h : s.Valid)
    (hs : src < 2^64) (hd : dst < 2^64) (u : Cell.Threads s) :
    let P := prog s src dst heap
    Args s src dst (P.env u) P.init := by
  let P := prog s src dst heap
  have addr : (P.env u).locate (.sp .param) =
      (init_digits_kernel.vars 0).locate u.1 u.2 .param := rfl
  have h_width : s.width < 2^32 := by have := h.width_le; omega
  have h_n : s.n < 2^32 := by have := h.n_le; omega
  have h_dim : s.dim < 2^32 := h.dim
  have h_count : s.count < 2^32 := by have := h.towers; omega
  have h_scale : s.scale < 2^32 := by have := h.gap_le; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=init_digits_kernel.params[1].name) (o:=0) (q:=src)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (by simpa using Nat.mod_eq_of_lt hs)
  · exact Word.param (name:=init_digits_kernel.params[2].name) (o:=0) (q:=dst)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=init_digits_kernel.params[0].name) (o:=16) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt h_width))
  · exact Word.param (name:=init_digits_kernel.params[0].name) (o:=4) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt h_n))
  · exact Word.param (name:=init_digits_kernel.params[0].name) (o:=72) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (ShapeFields.stride h)
  · exact Word.param (name:=init_digits_kernel.params[0].name) (o:=20) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h_dim))
  · exact Word.param (name:=init_digits_kernel.params[0].name) (o:=8) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 2).trans (Nat.mod_eq_of_lt h_count))
  · exact Word.param (name:=init_digits_kernel.params[0].name) (o:=24) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 6).trans (Nat.mod_eq_of_lt h_scale))

end Init

namespace Advance

def descriptor (s : Shape) (dst : ℕ) : Launch SampleOp :=
  Launch.grid1 .advance s.tiles [s.packed,dst]

abbrev call (s : Shape) (dst : ℕ) (heap : List Alloc) :=
  (descriptor s dst).native heap

abbrev prog (s : Shape) (dst : ℕ) (heap : List Alloc) : Machine (Cell.Threads s) :=
  (call s dst heap).prog advance_kernel

theorem ordinary : Ordinary advance_kernel := ⟨fun _ => rfl,rfl,rfl⟩

structure Args (s : Shape) (dst : ℕ) (e : Env Reg Loc) (M : Mem) : Prop where
  dst : Load e Word.Param M (.sp .param) 8 524288 dst
  width : Load e Word.Param M (.sp .param) 4 262160 s.width
  n : Load e Word.Param M (.sp .param) 4 262148 s.n
  stride : Load e Word.Param M (.sp .param) 8 262216 s.stride
  gap : Load e Word.Param M (.sp .param) 4 262172 s.gap

theorem arguments {dst : ℕ} {heap : List Alloc} (h : s.Valid)
    (hd : dst < 2^64) (u : Cell.Threads s) :
    let P := prog s dst heap
    Args s dst (P.env u) P.init := by
  let P := prog s dst heap
  have addr : (P.env u).locate (.sp .param) =
      (advance_kernel.vars 0).locate u.1 u.2 .param := rfl
  have h_width : s.width < 2^32 := by have := h.width_le; omega
  have h_n : s.n < 2^32 := by have := h.n_le; omega
  have h_gap : s.gap < 2^32 := by have := h.gap_le; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=advance_kernel.params[1].name) (o:=0) (q:=dst)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=advance_kernel.params[0].name) (o:=16) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt h_width))
  · exact Word.param (name:=advance_kernel.params[0].name) (o:=4) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt h_n))
  · exact Word.param (name:=advance_kernel.params[0].name) (o:=72) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        (ShapeFields.stride h)
  · exact Word.param (name:=advance_kernel.params[0].name) (o:=28) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
        ((pack_get 32 s.fields 7).trans (Nat.mod_eq_of_lt h_gap))

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
