import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePlan
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Subfield

/-! # Batch parameters and subword loads for the shared-memory kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


structure Parameters (b : Plan) (c : b.Index) (d : Job) (e : Env Reg Loc) (M : Mem) : Prop extends
    Batch b c d e M where
  columns : Param e M 8 524288 1
  n : Param e M 4 786432 b.n
  tile : Param e M 4 1048576 b.n
  offset : Param e M 8 1310720 b.offset

namespace Ready

theorem params (u : Ready κ b d heap t.1) (same : ∀ l, Word.Param l → M l = (b.fast κ heap).init l) :
    Parameters b t.1 d ((b.fast κ heap).env t) M := by
  have h := u.h.toValid
  have ho : b.offset < 2^64 := by have := h.chunk; have := h.polys; omega
  have addr : ((b.fast κ heap).env t).locate (.sp .param) =
      ((Plan.kernel κ).vars 0).locate t.1 t.2 .param := by cases κ <;> rfl
  refine ⟨batchArgs h u.placed u.args ?_,?_,?_,?_,?_⟩
  · exact Word.window (ℓ:=b.native κ heap) (d:=Plan.kernel κ) (c:=t.1) (t:=t.2)
      (name:=((Plan.kernel κ).params[0]'(by cases κ <;> decide)).name) (pre:=[])
      (post:=(Plan.kernel κ).params.tail) (by cases κ <;> rfl) (by simp)
      (fun j => (same _ ⟨_,j,rfl⟩).trans (by cases κ <;> rfl))
  · exact Word.param (name:=((Plan.kernel κ).params[1]'(by cases κ <;> decide)).name)
      (o:=0) (q:=1) (fun _ => id) (by unfold Env.elems;rw [addr];cases κ <;> rfl)
      (fun j => (same _ ⟨_,j,rfl⟩).trans (by cases κ <;> rfl))
      (by decide)
  · exact Word.param (name:=((Plan.kernel κ).params[2]'(by cases κ <;> decide)).name)
      (o:=0) (q:=b.n) (fun _ => id) (by unfold Env.elems;rw [addr];cases κ <;> rfl)
      (fun j => (same _ ⟨_,j,rfl⟩).trans (by cases κ <;> rfl))
      (by simpa using Nat.mod_eq_of_lt h.n32)
  · exact Word.param (name:=((Plan.kernel κ).params[3]'(by cases κ <;> decide)).name)
      (o:=0) (q:=b.n) (fun _ => id) (by unfold Env.elems;rw [addr];cases κ <;> rfl)
      (fun j => (same _ ⟨_,j,rfl⟩).trans (by cases κ <;> rfl))
      (by simpa using Nat.mod_eq_of_lt h.n32)
  · exact Word.param (name:=((Plan.kernel κ).params[4]'(by cases κ <;> decide)).name)
      (o:=0) (q:=b.offset) (fun _ => id) (by unfold Env.elems;rw [addr];cases κ <;> rfl)
      (fun j => (same _ ⟨_,j,rfl⟩).trans (by cases κ <;> rfl))
      (by simpa using Nat.mod_eq_of_lt ho)

theorem first (u : Ready κ b d heap t.1) :
    Parameters b t.1 d ((b.fast κ heap).env t) (b.fast κ heap).init :=
  u.params (fun _ _ => rfl)

theorem root_lt (u : Ready κ b d heap c) (hi : i < 2*b.n+2) : d.roots i < 2^64 :=
  (u.data.tw i hi).1

theorem factor_lt (u : Ready κ b d heap c) (hi : i < b.n) : factor d.toRow b.n i < 2^32 := by
  have := u.root_lt (show b.n+i < 2*b.n+2 by omega)
  unfold factor
  omega

theorem table_lt (u : Ready κ b d heap c) (hi : i < 2*b.n+2) : b.table c+8*i+4 < 2^64 := by
  have := u.args.tw.end_le u.placed
  omega

theorem get64 (u : Ready κ b d heap t.1) (hi : i < 2*b.n+2) :
    Load ((b.fast κ heap).env t) (d.read b) (b.fast κ heap).init
      (.sp .global) 8 (b.table t.1+8*i) (d.roots i) :=
  (u.data.tw i hi).load (u.args.tw.locate u.adm (ordinary κ) t.1 t.2 (by decide) hi)
    (fun _ a => .inl (.inr ⟨i,hi,a⟩))

theorem low (u : Ready κ b d heap t.1) (hi : i < 2*b.n+2)
    (same : ∀ l, d.tables b l → (b.fast κ heap).init l = M l) (ok : ∀ l, d.tables b l → R l) :
    Load ((b.fast κ heap).env t) R M (.sp .global) 4 (b.table t.1+8*i) (root d.toRow i) := by
  exact u.args.tw.field u.adm (ordinary κ) t.1 t.2 hi (o:=0) (s:=4)
    (by decide) (by decide) (by decide) (by decide)
    (u.data.tw.agree same i hi) (fun _ x => ok _ ⟨i,hi,x⟩) (by simp [root])

theorem high (u : Ready κ b d heap t.1) (hi : i < 2*b.n+2)
    (same : ∀ l, d.tables b l → (b.fast κ heap).init l = M l) (ok : ∀ l, d.tables b l → R l) :
    Load ((b.fast κ heap).env t) R M (.sp .global) 4 (b.table t.1+8*i+4)
      (d.roots i / 2^32) := by
  exact u.args.tw.field u.adm (ordinary κ) t.1 t.2 hi (o:=4) (s:=4)
    (by decide) (by decide) (by decide) (by decide)
    (u.data.tw.agree same i hi) (fun _ x => ok _ ⟨i,hi,x⟩)
    (Nat.mod_eq_of_lt (by have := u.root_lt hi; omega))

theorem src_lt (u : Ready κ b d heap c) (hi : i < b.n) : b.src c+4*i < 2^64 := by
  simpa only [u.h.four] using u.args.src.lt u.placed u.h.wpos hi

theorem dst_lt (u : Ready κ b d heap c) (hi : i < b.n) : b.dst c+4*i < 2^64 := by
  simpa only [u.h.four] using u.args.dst.lt u.placed u.h.wpos hi

theorem source_lt (u : Ready κ b d heap c) (hi : i < b.n) : d.src i < 2^32 := by
  simpa only [u.h.four] using (u.data.src i hi).1

theorem input (u : Ready κ b d heap t.1) (hi : i < b.n) :
    Load ((b.fast κ heap).env t) (d.read b) (b.fast κ heap).init .generic 4
      (b.src t.1+4*i) (d.src i) := by
  have a := (u.data.src i hi).load (u.args.src.generic u.placed u.adm (ordinary κ)
    rfl t.1 t.2 u.h.wpos hi) (R:=d.read b) (fun _ x => .inr ⟨i,hi,x⟩)
  rwa [u.h.four] at a

end Ready

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
