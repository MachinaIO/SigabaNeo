import SigabaNeoStd.Lattices.GPU.Run.Switching.Start

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Contiguous I/O shared by the two programs. -/

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

variable {v : Values} {M N : Mem} {R : WriteSet} {k : ℕ} {l : Loc} {a : Tile}

def each (j : ℕ) (v : Values) := (List.range 8).map fun r => v (pid j r)

theorem freeCells (t : GridId p) (free : ∀ l, R l → ¬space "smem" t.1 l)
    (a : Tile) (l : Loc) (h : written (eight (cell "smem" a t.1) t.2) l) : ¬R l :=
  fun r => free l r (region.space (member8 t.2.isLt h))

theorem freeStrip (k : ℕ) (w : isWritableAllocIdx 1 k = true)
    (t : GridId p) (a : Tile) (l : Loc)
    (h : written (eight (globalCell a k t.1) t.2) l) : ¬uses a t.1 l :=
  strip.free (member8 t.2.isLt h) w

theorem table_at (D : Device p P x L) (mem : Stable P M) (t : GridId p)
    (hj : j < m.tables p.l) (i : ℕ) (hi : i < 49168) (inc : ∀ l, ro 1 l → R l) :
    Load (P.env t) R M .generic 8 (off (tabPtr L j) (8*i)).toNat (p.limb j i).toNat := by
  rw [tabPtr,index_offset]
  exact D.table mem t hj hi inc

theorem sharedLine (D : Device p P x L) (h : holds "smem" .line t.1 v M) (r : Fin 8) :
    Load (P.env t) (uses .line t.1) M (.sp .shared) 8
      (low32 (off (u (addressOf .line t.2)) (2048*r.val))).toNat
      (v (pid t.2 r)).toNat := by
  rw [line_address]
  have hi := pid8_lt t.2 r.isLt
  exact h.load (D.array t) hi (fun _ e => .inr ⟨_,hi,e⟩)

theorem saveLine (D : Device p P x L) (h : holds "smem" .line t.1 v N) (r : Fin 8) :
    Store (P.env t) N (.sp .shared) 8
      (low32 (off (low32 (1024 + shl32 (u t.2) 3)) (2048*r.val))).toNat
      (v (pid t.2 r)).toNat (cell "smem" .line t.1 (pid t.2 r)) := by
  rw [line_store]
  exact h.store (D.array t) (pid8_lt t.2 r.isLt)

def initialWord (p : Param m) (x : Data) (c i : ℕ) :=
  x.src (8192*p.srcRow c + Tile.line.pos c i)

theorem initialLoad (D : Device p P x L) (t : GridId p) (mem : Stable P M)
    (hc : t.1.val < 4*p.rows) (base : UInt64)
    (eq : base = address (u (L.inAddrs m.src)) (8192*p.srcRow t.1 + Tile.line.pos t.1 t.2))
    (r : Fin 8) :
    Load (P.env t) (inputs blank) M .generic 8 (off base (2048*r.val)).toNat
      (initialWord p x t.1 (pid t.2 r)).toNat := by
  rw [eq,line_pos]
  exact D.source mem t (p.source_lt t.1 hc (pid8_lt t.2 r.isLt)) (fun _ => Or.inl)

theorem saveFirst (D : Device p P x L) (M : Mem) (t : GridId p)
    (hc : t.1.val < 4*p.rows) (base : UInt64)
    (eq : base = address (u L.scratchAddr) (Tile.line.word t.1 t.2)) (r : Fin 8) :
    Store (P.env t) (record M 3 (p.localView x)) (.sp .global) 8
      (off base (2048*r.val)).toNat (p.localInv x t.1 (pid t.2 r)).toNat
      (globalCell .line 3 t.1 (pid t.2 r)) := by
  have hi := pid8_lt t.2 r.isLt
  rw [eq,line_offset]
  have h := D.storeScratch t (Tile.line.word_lt hc hi) (recorded M 3 _ (p.localView x))
  rw [Param.localView,Tile.owner_word _ _ hi,Tile.index_word _ _ hi] at h
  exact h

def firstRoute (p : Param m) (c : Fin p.grid) :=
  if c.val < 4*p.rows then Route.through .line blank else Route.idle

theorem inactive (D : Device p P x L) {y : State (GridId p)}
    (stable : Stable P y.mem) (init : At c y 0 (initialRegs p))
    (hc : ¬c.val < 4*p.rows) :
    Result P c .idle 3 (p.localView x) (firstEnd m) (pre1 p L) y := by
  refine Result.idle D (by cases m <;> rfl) init ?_
  intro t s ht hs
  exact skipFirst D stable (by rw [show t.1 = c from ht];exact hc) hs

end SigabaNeo.Lattices.GPU.Switching
