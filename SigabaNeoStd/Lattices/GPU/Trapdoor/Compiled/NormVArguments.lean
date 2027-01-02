import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVTrees

/-! # Parameter loads in the vector norm and its partial sums -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape}

def descriptor (s : Shape) (src dst : ℕ) : Launch SampleOp :=
  Launch.grid1 .normV s.tiles [s.packed,src,dst]

abbrev call (s : Shape) (src dst : ℕ) (heap : List Alloc) :=
  (descriptor s src dst).native heap

abbrev prog (s : Shape) (src dst : ℕ) (heap : List Alloc) : Machine (Lanes s) :=
  (call s src dst heap).prog norm_v_kernel

theorem ordinary : Ordinary norm_v_kernel := ⟨fun _ => rfl,rfl,rfl⟩

structure Args (s : Shape) (src dst : ℕ) (e : Env Reg Loc) (M : Mem) : Prop where
  src : Load e Word.Param M (.sp .param) 8 524288 src
  dst : Load e Word.Param M (.sp .param) 8 786432 dst
  width : Load e Word.Param M (.sp .param) 4 262160 s.width
  n : Load e Word.Param M (.sp .param) 4 262148 s.n
  stride : Load e Word.Param M (.sp .param) 8 262216 s.stride
  dim : Load e Word.Param M (.sp .param) 4 262164 s.dim
  count : Load e Word.Param M (.sp .param) 4 262152 s.count
  scale : Load e Word.Param M (.sp .param) 4 262168 s.scale
  components : Load e Word.Param M (.sp .param) 4 262192 s.components
  tiles : Load e Word.Param M (.sp .param) 8 262224 s.tiles

set_option exponentiation.threshold 832 in
theorem arguments {src dst : ℕ} {heap : List Alloc} (h : s.Valid)
    (hs : src < 2^64) (hd : dst < 2^64) (u : Lanes s) {M : Mem}
    (same : ∀ l, Word.Param l → M l = (prog s src dst heap).init l) :
    let P := prog s src dst heap
    Args s src dst (P.env u) M := by
  let P := prog s src dst heap
  have addr : (P.env u).locate (.sp .param) =
      (norm_v_kernel.vars 0).locate u.1 u.2 .param := rfl
  have h_width : s.width < 2^32 := by have := h.width_le; omega
  have h_n : s.n < 2^32 := by have := h.n_le; omega
  have h_dim : s.dim < 2^32 := h.dim
  have h_count : s.count < 2^32 := by have := h.towers; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=norm_v_kernel.params[1].name) (o:=0) (q:=src)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        (by simpa using Nat.mod_eq_of_lt hs)
  · exact Word.param (name:=norm_v_kernel.params[2].name) (o:=0) (q:=dst)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=16) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        ((pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt h_width))
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=4) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt h_n))
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=72) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        (ShapeFields.stride h)
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=20) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h_dim))
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=8) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        ((pack_get 32 s.fields 2).trans (Nat.mod_eq_of_lt h_count))
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=24) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        ((pack_get 32 s.fields 6).trans (Nat.mod_eq_of_lt (show s.scale < 2^32 by have := h.gap_le; omega)))
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=48) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        ((pack_get 32 s.fields 12).trans (Nat.mod_eq_of_lt (j32 s)))
  · exact Word.param (name:=norm_v_kernel.params[0].name) (o:=80) (q:=s.packed)
        (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
        (tiles_field h)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
