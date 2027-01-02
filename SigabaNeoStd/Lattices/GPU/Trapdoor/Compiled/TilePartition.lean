import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileOwnership

/-! # The disjoint 128-word regions of warp-local passes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

variable {x y z : State b.Tiles} {l : Loc} {prev w : Bool}


abbrev Part (b : Plan) := Flexible.Warp b.m

def slice (b : Plan) (c : ℕ) (p : Part b) (l : Loc) :=
  ∃ i < b.n, i/128 = p.val ∧ cell c i l
def warpReads (b : Plan) (c : ℕ) (p : Part b) (l : Loc) :=
  tables b c l ∨ slice b c p l

variable {p q : Part b}

theorem subSlice (a : slice b i p l) : row b i l := by
  obtain ⟨_,hi,_,x⟩ := a
  exact ⟨_,hi,x⟩

theorem subRow (a : row b i l) : area b i l := (area_iff _).mpr (.inl a)

theorem sliceReads (h : warpReads b i p l) : area b i l :=
  (area_iff _).mpr (h.elim Or.inr fun w => .inl (subSlice w))

theorem sliceFree (p q : Part b) (l : Loc) (a : slice b i p l)
    (h : warpReads b i q l ∨ slice b i q l) : p = q := by
  have w : slice b i q l := h.elim (fun r => r.resolve_left (disjoint (subSlice a))) id
  obtain ⟨u,_,e,x⟩ := a
  obtain ⟨v,_,f,y⟩ := w
  apply Fin.ext
  rw [← e,(SharedArray.sameCell x y).2,f]

theorem sliced (h : b.Tiled κ) (l : Loc) : row b i l ↔ ∃ p, slice b i p l := by
  constructor
  · rintro ⟨j,hj,x⟩
    have := h.exact
    exact ⟨⟨j/128,by omega⟩,j,hj,rfl,x⟩
  · exact fun ⟨_,x⟩ => subSlice x

theorem warpIdx (hs : s ≤ 5) (a : b.Lane) (h : own b i s 2 a l)
    (u : b.Tiled κ) (fit : s+2 ≤ b.n.log2) :
    slice b i (Flexible.idOf a) l := by
  obtain ⟨k,hk,v⟩ := (four_owned l).mpr h
  have hg : a.val < b.n/2^2 := by change a.val < b.n/4;rw [threads];exact a.isLt
  have lt := (groups u.powers fit).inside hg hk
  exact ⟨_,lt,slot_warp hs hk a.val,v⟩

theorem inSlice (hs : s ≤ 5) (h : b.Tiled κ) (fit : s+2 ≤ b.n.log2) (l : Loc) :
    slice b c p l ↔ ∃ t, Flexible.warp c p t ∧ own b c s 2 t.2 l := by
  constructor
  · intro v
    obtain ⟨a,w⟩ := (row_iff h fit _).mp (subSlice v)
    exact ⟨(c,a),⟨rfl,sliceFree _ _ _ (warpIdx hs a w h fit) (.inr v)⟩,w⟩
  · rintro ⟨t,ht,v⟩
    rw [← ht.2]
    exact warpIdx hs _ v h fit

def Warps (b : Plan) (κ : Bool) (heap : List Alloc) (c : b.Index) (x y : State b.Tiles) :=
  ∀ p, Spec (b.fast κ heap) (Flexible.warp c p) 1 (warpReads b c p) (slice b c p) x y

def Between (b : Plan) (κ : Bool) (heap : List Alloc) (c : b.Index) (x y : State b.Tiles) :=
  Spec (b.fast κ heap) (Flexible.block c) 2 (area b c) (row b c) x y

def Stable (b : Plan) (c : b.Index) (x y : State b.Tiles) :=
  ∀ l, tables b c l → x.mem l = y.mem l

theorem Stable.trans (a : Stable b c x y) (b' : Stable b c y z) : Stable b c x z :=
  fun l h => (a l h).trans (b' l h)

theorem Warps.join (h : b.Tiled κ) (u : Warps b κ heap c x y)
    (a : Flexible.At (b.fast κ heap) c y .cta) : Between b κ heap c x y :=
  (h.shapeOf heap).join _ _ (fun _ _ => sliceReads) (sliced h) sliceFree u a

theorem Warps.more (h : b.Tiled κ) (u : Warps b κ heap c x y)
    (a : Flexible.At (b.fast κ heap) c y .warp) (v : Warps b κ heap c (advance y) z)
    (fixed : Stable b c x y) : Warps b κ heap c x z := by
  intro p
  have w := (h.shapeOf heap).releaseWarp (u p) a
  have init : ∀ l, warpReads b c p l → ¬slice b c p l → x.mem l = (advance y).mem l :=
    fun l r n => fixed l (r.resolve_right n)
  simpa only [or_self] using w.seq (v p) init (fun _ h n => (n h).elim)

def access (b : Plan) (d : Job) (c : b.Index) (l : Loc) := d.read b l ∨ area b c l

def Prefix (b : Plan) (d : Job) (κ : Bool) (heap : List Alloc) (c : b.Index) (x : State b.Tiles) :=
  let P := b.fast κ heap
  Spec P (Flexible.block c) 2 (access b d c) (area b c) (initial P) x

theorem Prefix.extend (u : Prefix b d κ heap c x) (v : Between b κ heap c x y)
    (fixed : Stable b c x y) : Prefix b d κ heap c y := by
  have q := Spec.seq u v (fun _ a n => (n a).elim)
    (fun l h n => fixed l (((area_iff _).mp h).resolve_left n))
  have e : (fun l => area b c l ∨ row b c l) = area b c :=
    funext fun l => propext ⟨fun h => h.elim id subRow,Or.inl⟩
  rw [e] at q
  exact q.inputs (fun _ h => h.elim id Or.inr)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
