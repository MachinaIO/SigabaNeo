import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttBatch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ViewArgs

/-! # By-value parameters shared by the three transform entry points -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


def Plan.recBase (b : Plan) (c : ℕ) := 262144+48*b.z c
def Plan.twBase (b : Plan) (c : ℕ) := 262144+8*b.z c

structure Batch (b : Plan) (c : b.Index) (d : Job) (e : Env Reg Loc) (M : Mem) : Prop where
  src : ViewArgs e M (b.recBase c) (b.limb c).src b.stride b.stride b.w b.w d.p
  dst : ViewArgs e M (b.recBase c+768) (b.limb c).dst b.stride b.stride b.w b.w d.p
  root : Param e M 8 (b.twBase c+1536) (b.table c)
  shoup : Param e M 8 (b.twBase c+1664) (b.table c+8*b.n)
  inv : Param e M 8 (b.twBase c+1792) (b.table c+8*(2*b.n))
  fac : Param e M 8 (b.twBase c+1920) (b.table c+8*(2*b.n+1))

structure Args (b : Plan) (c : b.Index) (d : Job) (e : Env Reg Loc) (M : Mem) : Prop extends
    Batch b c d e M where
  n : Param e M 4 524288 b.n
  offset : Param e M 8 786432 b.offset
  inverse : Param e M 1 1048576 b.inv.toNat

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


theorem Plan.Valid.z16 (h : b.Valid) (c : b.Index) : b.z c < 16 :=
  (h.z_lt c).trans_le h.shape.2.2

theorem Plan.Valid.n32 (h : b.Valid) : b.n < 2^32 := by have := h.size; omega
theorem Plan.Valid.w32 (h : b.Valid) : b.w < 2^32 := by have := h.width; omega

theorem Job.Layout.src_lt (u : d.Layout b c heap) (h : b.Valid) (pl : Placed heap) :
    b.src c < 2^64 := by simpa using u.src.lt pl h.wpos h.pos

theorem Job.Layout.dst_lt (u : d.Layout b c heap) (h : b.Valid) (pl : Placed heap) :
    b.dst c < 2^64 := by simpa using u.dst.lt pl h.wpos h.pos

theorem batchArgs (h : b.Valid) (pl : Placed heap) (u : d.Layout b c heap)
    (r : Word.Window e M 262144 2048 8 b.packed) : Batch b c d e M := by
  have z := h.z16 c
  have fields (o a : ℕ) (ho : o%8 = 0) (l : o+48 ≤ 2048)
      (ha : a < 2^64) (sl : Slice b.packed o 48 (b.view (b.limb c) a)) :
      ViewArgs e M (262144+o) a b.stride b.stride b.w b.w d.p := by
    simp only [Plan.view,Launch.view,Bool.false_eq_true,ite_false,Nat.one_mul,u.modulus] at sl
    exact viewArgs r sl ho l ha h.step h.step (h.w32.trans (by decide)) h.w32 u.bound
  have ptr (i k : ℕ) (hi : i < 4) (hk : k < 2*b.n+2) (eq : b.pointerList.getD i 0 = b.ptrs k) :
      Param e M 8 (b.twBase c + (1536+128*i)) (b.table c + 8*k) := by
    have sl := h.pointer eq c (u.tw.lt pl (by decide) hk)
    unfold Plan.twBase
    rw [show 262144+8*b.z c+(1536+128*i) = 262144+(1536+128*i+8*b.z c) by omega]
    exact sl.load r (by decide) (by decide) (by omega) (by omega)
  have ls := u.src_lt h pl
  have ld := u.dst_lt h pl
  unfold Plan.src at ls
  unfold Plan.dst at ld
  refine ⟨fields _ _ (by omega) (by omega) (by omega) (h.src_view c),?_,?_,
    ptr 1 b.n (by decide) (by omega) rfl,ptr 2 (2*b.n) (by decide) (by omega) rfl,
    ptr 3 (2*b.n+1) (by decide) (by omega) rfl⟩
  · rw [show b.recBase c+768 = 262144+(768+48*b.z c) by unfold Plan.recBase; omega]
    exact fields _ _ (by omega) (by omega) (by omega) (h.dst_view c)
  · simpa using ptr 0 0 (by decide) (by omega) rfl

theorem arguments (h : b.Valid) (pl : Placed heap) (u : d.Layout b t.1 heap)
    (same : ∀ l, Word.Param l → M l = (b.prog heap).init l) :
    Args b t.1 d ((b.prog heap).env t) M := by
  have ho : b.offset < 2^64 := by have := h.chunk; have := h.polys; omega
  have addr : ((b.prog heap).env t).locate (.sp .param) =
      (transform_kernel.vars 0).locate t.1 t.2 .param := rfl
  refine ⟨batchArgs h pl u ?_,?_,?_,?_⟩
  · exact Word.window (ℓ:=b.call heap) (d:=transform_kernel) (c:=t.1) (t:=t.2)
      (name:=transform_kernel.params[0].name) (pre:=[])
      (post:=(transform_kernel.vars 0).vars.tail) rfl (by simp) (fun j => same _ ⟨_,j,rfl⟩)
  · exact Word.param (name:=transform_kernel.params[1].name) (o:=0) (q:=b.n)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt h.n32)
  · exact Word.param (name:=transform_kernel.params[2].name) (o:=0) (q:=b.offset)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by simpa using Nat.mod_eq_of_lt ho)
  · exact Word.param (name:=transform_kernel.params[3].name) (o:=0) (q:=b.inv.toNat)
      (fun _ => id) (by unfold Env.elems; rw [addr]; rfl) (fun j => same _ ⟨_,j,rfl⟩)
      (by cases b.inv <;> decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
