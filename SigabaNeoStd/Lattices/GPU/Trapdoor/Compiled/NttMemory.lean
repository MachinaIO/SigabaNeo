import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttArgs
import SigabaNeoStd.GPU.PTX.Block.Stride
import SigabaNeoStd.GPU.PTX.Block.Truncate

/-! # Memory before the initial copy, between stages, and after scaling -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


/-- All blocks use the same launch. A row proof observes only the bytes
read or written by that block. -/
structure Setup (b : Plan) (d : Job) (heap : List Alloc) (c : b.Index) : Prop where
  valid : b.Valid
  placed : Placed heap
  args : d.Layout b c heap
  free : d.Private b
  adm : (b.call heap).Admits transform_kernel
  data : d.Data b (b.prog heap).init

def Job.stageAt (d : Job) (b : Plan) (heap : List Alloc) (i : ℕ) :=
  d.image b (b.prog heap).init (d.stages b.w b.n b.inv i)

def Job.after (d : Job) (b : Plan) (heap : List Alloc) :=
  d.image b (b.prog heap).init (d.result b.w b.n b.inv)

def Job.pairAt (d : Job) (b : Plan) (h i : ℕ) (l : Loc) :=
  ∃ a, d.output.cell b.w (position h i a) l

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


theorem Job.Private.protect (a : d.Private b) (l : Loc) (wr : d.dest b l) :
    ¬d.readOnly b l := fun h => h.elim (Span.notParam wr) (a.apart l wr)

theorem Job.Private.one (a : d.Private b) :
    Stride.Independent b.n (d.readOnly b) (d.input.cell b.w) (d.output.cell b.w) where
  free i hi l wr := a.protect l ⟨i,hi,wr⟩
  separate i hi j hj l wr k := k.elim (a.aliasing i hi j hj l wr) (Span.unique wr)

theorem Job.Private.last (a : d.Private b) :
    Stride.Independent b.n (d.readOnly b) (d.output.cell b.w) (d.output.cell b.w) where
  free i hi l wr := a.protect l ⟨i,hi,wr⟩
  separate _ _ _ _ _ wr k := Span.unique wr (k.elim id id)

theorem Job.Private.two {h : ℕ} (a : d.Private b) (r : Pairing b.n h) :
    Stride.Independent (b.n/2) (d.readOnly b) (d.pairAt b h) (d.pairAt b h) where
  free := by
    rintro i hi l ⟨s,x⟩
    exact a.protect l ⟨_,r.inside hi s,x⟩
  separate := by
    rintro i hi j hj l ⟨x,g⟩ k
    obtain ⟨y,r'⟩ := k.elim id id
    exact (Pairing.injective r.pos (Span.unique g r')).1

theorem Job.pair_cover {h : ℕ} (d : Job) (r : Pairing b.n h) (l : Loc) :
    d.dest b l ↔ ∃ i < b.n/2, d.pairAt b h i l := by
  constructor
  · rintro ⟨i,hi,a⟩
    exact ⟨_,r.owner_lt hi,second h i,by rwa [Pairing.both h i r.pos]⟩
  · rintro ⟨i,hi,s,g⟩
    exact ⟨_,r.inside hi s,g⟩

namespace Setup

theorem first (u : Setup b d heap t.1) :
    Args b t.1 d ((b.prog heap).env t) (b.prog heap).init :=
  arguments u.valid u.placed u.args (fun _ _ => rfl)

theorem stays (u : Setup b d heap c) (i : ℕ) (l : Loc) (a : d.readOnly b l) :
    (b.prog heap).init l = d.stageAt b heap i l :=
  (Span.outside u.valid.wpos (fun w => u.free.protect _ w a)).symm

theorem current (u : Setup b d heap t.1) (i : ℕ) :
    Args b t.1 d ((b.prog heap).env t) (d.stageAt b heap i) :=
  arguments u.valid u.placed u.args (fun _ x => (u.stays i _ (.inl x)).symm)

theorem input (u : Setup b d heap t.1) (hi : i < b.n) (ok : ∀ l, d.input.cell b.w i l → R l) :
    Load ((b.prog heap).env t) R (b.prog heap).init .generic b.w (b.src t.1+b.w*i) (d.src i) :=
  (u.data.src i hi).load (u.args.src.generic u.placed u.adm ordinary rfl t.1 t.2 u.valid.wpos hi) ok

theorem read (u : Setup b d heap t.1) (hi : i < b.n) (j : ℕ)
    (ok : ∀ l, d.output.cell b.w i l → R l) :
    Load ((b.prog heap).env t) R (d.stageAt b heap j) .generic b.w (b.dst t.1+b.w*i)
      (d.stages b.w b.n b.inv j i) :=
  (Span.painted (u:=d.output) (M:=(b.prog heap).init) (fun k _ => d.stages_lt b.w b.n b.inv j k)
    i hi).load (u.args.dst.generic u.placed u.adm ordinary rfl t.1 t.2 u.valid.wpos hi) ok

theorem write (u : Setup b d heap t.1) (hi : i < b.n) {v : ℕ → ℕ}
    (lim : ∀ k < b.n, v k < 2^(8*b.w)) {x : ℕ} (eq : v i = x%2^(8*b.w)) :
    Store ((b.prog heap).env t) (d.image b (b.prog heap).init v)
      .generic b.w (b.dst t.1+b.w*i) x (d.output.cell b.w i) := by
  have atPos : Word.At (d.image b (b.prog heap).init v) d.output.slot
      (d.output.start+b.w*i) b.w (v i) := Span.painted lim i hi
  rw [eq] at atPos
  exact atPos.storeLow (u.args.dst.generic u.placed u.adm ordinary rfl t.1 t.2 u.valid.wpos hi)

theorem root (u : Setup b d heap t.1) (hi : i < 2*b.n+2)
    (same : ∀ l, d.tables b l → (b.prog heap).init l = M l) (ok : ∀ l, d.tables b l → R l) :
    Load ((b.prog heap).env t) R M (.sp .global) 8 (b.table t.1+8*i) (d.roots i) :=
  ((u.data.tw.agree same) i hi).load (u.args.tw.locate u.adm ordinary t.1 t.2 (by decide) hi)
    (fun _ h => ok _ ⟨i,hi,h⟩)

theorem table_lt (u : Setup b d heap c) (hi : i < 2*b.n+2) : b.table c+8*i < 2^64 :=
  u.args.tw.lt u.placed (by decide) hi

theorem src_lt (u : Setup b d heap c) (hi : i < b.n) : b.src c+b.w*i < 2^64 :=
  u.args.src.lt u.placed u.valid.wpos hi

theorem dst_lt (u : Setup b d heap c) (hi : i < b.n) : b.dst c+b.w*i < 2^64 :=
  u.args.dst.lt u.placed u.valid.wpos hi

theorem root_lt (u : Setup b d heap c) (hi : i < 2*b.n+2) : d.roots i < 2^64 :=
  (u.data.tw i hi).1

theorem src64 (u : Setup b d heap c) (hi : i < b.n) : d.src i < 2^64 :=
  (u.data.src i hi).1.trans_le u.valid.w64

theorem val64 (u : Setup b d heap c) (i j : ℕ) : d.stages b.w b.n b.inv j i < 2^64 :=
  (d.stages_lt b.w b.n b.inv j i).trans_le u.valid.w64

end Setup

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
