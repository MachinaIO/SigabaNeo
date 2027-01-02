import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLayout

/-! # The launch fields retained through the row loop and the barrier -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

structure Args (s : Shape) (key : ℕ) (e : Env Reg Loc) (M : Mem) : Prop where
  key : Load e Word.Param M (.sp .param) 8 524288 key
  n : Load e Word.Param M (.sp .param) 4 262148 s.n
  count : Load e Word.Param M (.sp .param) 4 262152 s.count
  width : Load e Word.Param M (.sp .param) 4 262160 s.width
  dim : Load e Word.Param M (.sp .param) 4 262164 s.dim
  m : Load e Word.Param M (.sp .param) 4 262264 s.m
  digits : VectorAt e Word.Param M (.sp .param) 4 262152 [s.count,s.digits]
  dims : VectorAt e Word.Param M (.sp .param) 4 262160 [s.width,s.dim]
  config : VectorAt e Word.Param M (.sp .param) 4 262168 [s.scale,s.gap]
  secret : VectorAt e Word.Param M (.sp .param) 4 262264 [s.m,s.sampling.radius]

variable {s : Shape} {key : ℕ} {heap : List Alloc}

set_option exponentiation.threshold 1536 in
theorem arguments (h : s.Valid) (hk : key < 2^64) (t : Lanes s) {M : Mem}
    (same : ∀ l, Word.Param l → M l = (prog s key heap).init l) :
    Args s key ((prog s key heap).env t) M := by
  have addr : ((prog s key heap).env t).locate (.sp .param) =
      (norm_kernel.vars 0).locate t.1 t.2 .param := rfl
  have h_n : s.n < 2^32 := by have := h.n_le; omega
  have h_width : s.width < 2^32 := by have := h.width_le; omega
  have h_count : s.count < 2^32 := by have := h.towers.2; omega
  have h_digits : s.digits < 2^32 := by have := h.digits.2; omega
  have h_dim := h.dim
  have h_m := h.m_range.2
  have h_radius : s.sampling.radius < 2^32 := h.sampling.radius.trans (by decide)
  have h_scale : s.scale < 2^32 := by have := h.gap_le; omega
  have h_gap : s.gap < 2^32 := by have := h.gap_le; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=norm_kernel.params[1].name) (o:=0) (q:=key)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt hk)
  · exact Word.param (name:=norm_kernel.params[0].name) (o:=4) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt h_n))
  · exact Word.param (name:=norm_kernel.params[0].name) (o:=8) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 2).trans (Nat.mod_eq_of_lt h_count))
  · exact Word.param (name:=norm_kernel.params[0].name) (o:=16) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt h_width))
  · exact Word.param (name:=norm_kernel.params[0].name) (o:=20) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h_dim))
  · exact Word.param (name:=norm_kernel.params[0].name) (o:=120) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 30).trans (Nat.mod_eq_of_lt h_m))
  · exact Word.pair (name:=norm_kernel.params[0].name) (o:=8) (q:=s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 2).trans (Nat.mod_eq_of_lt h_count)) ((pack_get 32 s.fields 3).trans (Nat.mod_eq_of_lt h_digits))
  · exact Word.pair (name:=norm_kernel.params[0].name) (o:=16) (q:=s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt h_width)) ((pack_get 32 s.fields 5).trans (Nat.mod_eq_of_lt h_dim))
  · exact Word.pair (name:=norm_kernel.params[0].name) (o:=24) (q:=s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 6).trans (Nat.mod_eq_of_lt h_scale)) ((pack_get 32 s.fields 7).trans (Nat.mod_eq_of_lt h_gap))
  · exact Word.pair (name:=norm_kernel.params[0].name) (o:=120) (q:=s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      ((pack_get 32 s.fields 30).trans (Nat.mod_eq_of_lt h_m)) ((pack_get 32 s.fields 31).trans (Nat.mod_eq_of_lt h_radius))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
