import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileHistory

/-! # Reading the final shared row and writing a strided output view -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def readingBack (b : Plan) (d : Job) (c : b.Index) (l : Loc) :=
  d.readOnly b l ∨ area b c l

def outgoing (b : Plan) (d : Job) (a : b.Lane) (k : ℕ) := d.output.cell b.w (idx b a k)

def putRow (b : Plan) (d : Job) (κ : Bool) (heap : List Alloc) (v : ℕ → ℕ) :=
  d.image b (current b d κ heap v) (finalRow d.toRow b.n κ v)

theorem paramBack (l : Loc) (x : Word.Param l) : readingBack b d c l := .inl (.inl x)
theorem tableBack (l : Loc) (x : d.tables b l) : readingBack b d c l := .inl (.inr x)

theorem keepTable (v : ℕ → ℕ) (l : Loc) (x : d.tables b l) :
    (b.fast κ heap).init l = current b d κ heap v l := keep_read v l (.inl (.inr x))

theorem Ready.lastArgs (u : Ready κ b d heap t.1) (v : ℕ → ℕ) :
    Parameters b t.1 d ((b.fast κ heap).env t) (current b d κ heap v) :=
  u.params (fun _ x => (keep_read v _ (paramRead _ x)).symm)

theorem Ready.sharedOut (u : Ready κ b d heap t.1) (hi : i < b.n) (sm : Tile.Small v)
    (eq : j = addr i) :
    Load ((b.fast κ heap).env t) (readingBack b d t.1) (current b d κ heap v)
      (.sp .shared) 4 (atShared j) (v i) :=
  byLoad (contents.value (filled _ b d t.1 v) u.h hi sm (fun _ x => .inr ⟨i,by omega,x⟩))
    (atShared_eq (by have := u.h.hi;omega) eq)

theorem final_lt (h : b.Tiled κ) (d : Job) (sm : Tile.Small v) (i : ℕ) :
    finalRow d.toRow b.n κ v i < 2^(8*b.w) := by
  rw [h.four,finalRow]
  split
  · exact product_lt d _ _ _
  · exact sm i

theorem Ready.send (u : Ready κ b d heap t.1) (sm : Tile.Small v)
    (hi : i < b.n) (ix : j = i) (eq : k = finalRow d.toRow b.n κ v i) :
    Store ((b.fast κ heap).env t) (putRow b d κ heap v) .generic 4
      (viewOffset b t.1 (b.limb t.1).dst j) k (d.output.cell b.w i) := by
  have atPos : Word.At (putRow b d κ heap v) d.output.slot (d.output.start+b.w*i) b.w
      (finalRow d.toRow b.n κ v i) := Span.painted (fun j _ => final_lt u.h d sm j) i hi
  have wr := atPos.store (u.args.dst.generic u.placed u.adm (ordinary κ) rfl t.1 t.2 u.h.wpos hi)
  have tgt := viewOffset_eq (c:=t.1) (p:=(b.limb t.1).dst) u.h ix (u.dst_lt hi)
  rw [tgt,eq,← u.h.four]
  exact wr

theorem invAddress (h : b.Valid) (c : b.Index) :
    ofInt 64 ((↑(b.twBase c+1536:ℕ):ℤ) + 256) = b.twBase c+1792 ∧
    ofInt 64 ((↑(b.twBase c+1536:ℕ):ℤ) + 384) = b.twBase c+1920 := by
  have := h.z16 c
  unfold Plan.twBase
  exact ⟨paramShift (by omega) (by omega),paramShift (by omega) (by omega)⟩

theorem Ready.invN (u : Ready true b d heap t.1) (v : ℕ → ℕ) :
    Load ((b.fast true heap).env t) (readingBack b d t.1) (current b d true heap v)
      (.sp .global) 4 (IntOp.disp (b.table t.1+8*(2*b.n))) (root d.toRow (2*b.n)) :=
  byLoad (u.low (i:=2*b.n) (by omega) (keepTable v) tableBack)
    (disp_eq (by have := u.table_lt (show 2*b.n < 2*b.n+2 by omega);omega))

theorem Ready.scaleFactor (u : Ready true b d heap t.1) (v : ℕ → ℕ) :
    Load ((b.fast true heap).env t) (readingBack b d t.1) (current b d true heap v)
      (.sp .global) 4 (ofInt 64 ((↑(b.table t.1+8*(2*b.n+1):ℕ):ℤ)+4))
      (d.roots (2*b.n+1)/2^32) :=
  byLoad (u.high (i:=2*b.n+1) (by omega) (keepTable v) tableBack)
    (paramShift (by omega) (u.table_lt (by omega)))

theorem Ready.scale_out (u : Ready true b d heap c) (sm : Tile.Small v) (hi : i < b.n) :
    mulOp (mulOp (v i) (root d.toRow (2*b.n)) (d.roots (2*b.n+1)/2^32) (d.p%2^32))
      (root d.toRow i) (factor d.toRow b.n i) (d.p%2^32) = finalRow d.toRow b.n true v i := by
  have le := u.root_lt (show 2*b.n+1 < 2*b.n+2 by omega)
  rw [mul_eq (sm i) (by omega) (res_lt _) _]
  exact mul_root d (x:=scaled d.toRow b.n (v i)) (res_lt _) (u.factor_lt hi)

theorem nextExt (h : b.Tiled κ) (hi : i < b.n) (e : j = i) : extend j = i :=
  by rw [e,extend_eq (hi.trans h.n32)]

theorem fromLane (h : b.Tiled κ) (a : b.Lane) :
    advanceIndex b (narrow a.val) = idx b a 1 := by
  rw [narrow_eq (by have := h.sizeOf;omega)]
  exact advanceIndex_eq h a (by decide : 0+1 < 4)

theorem indexed (h : b.Tiled κ) (a : b.Lane) (le : k+1 < 4)
    (e : j = idx b a k) : advanceIndex b j = idx b a (k+1) :=
  e.symm ▸ advanceIndex_eq h a le

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
