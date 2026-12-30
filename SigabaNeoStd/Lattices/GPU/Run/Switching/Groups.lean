import SigabaNeoStd.Lattices.GPU.Run.Switching.Pipeline

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Transfer of eight words per lane. Shared memory is addressed by
a padded or contiguous position, global memory by its owning tile. -/


def eight (F : ℕ → WriteSet) (j : ℕ) := (List.range 8).map fun r => F (pid j r)
def group (F : ℕ → WriteSet) (l : Loc) := ∃ i < 2048, F i l
def globalCell (a : Tile) (k c i : ℕ) := piece k (a.word c i)
def strip (a : Tile) (k c : ℕ) := group (globalCell a k c)

def Unique (F : ℕ → WriteSet) :=
  ∀ i < 2048, ∀ j < 2048, ∀ l, F i l → F j l → i = j

variable {k c d i j r : ℕ} {a : Tile} {l : Loc} {F : ℕ → WriteSet}

theorem pid8_lt (j : Fin 256) (hr : r < 8) : pid j r < 2048 := by unfold pid;omega

theorem piece.unique (h : piece k i l) (g : piece k j l) : i = j := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨r,hr,he⟩ := g
  have e := (Loc.heap.inj he).2
  omega

theorem piece.onHeap (h : piece k i l) : ∃ j, l = .heap k j := by
  obtain ⟨s,_,rfl⟩ := h;exact ⟨_,rfl⟩

theorem piece.free (h : piece k i l) (w : isWritableAllocIdx 1 k = true) : ¬ro 1 l := by
  obtain ⟨_,rfl⟩ := h.onHeap
  simp [Block.ro,w]

theorem strip.onHeap (h : strip a k c l) : ∃ j, l = .heap k j := by
  obtain ⟨_,_,h⟩ := h;exact piece.onHeap h

theorem strip.free (h : strip a k c l) (w : isWritableAllocIdx 1 k = true) : ¬uses a d l := by
  obtain ⟨i,_,h⟩ := h
  exact fun g => g.elim (piece.free h w) (fun hs => hs.space.heap h)

theorem strip.apart (h : strip a k c l) (g : strip a k d l) : c = d := by
  obtain ⟨_,hi,h⟩ := h
  obtain ⟨_,hj,g⟩ := g
  exact (a.unique hi hj (piece.unique h g)).1

theorem strip.covers (a : Tile) (k i : ℕ) (h : piece k i l) : strip a k (a.owner i) l :=
  ⟨a.index i,a.index_lt i,by rwa [globalCell,a.cover]⟩

theorem cell_unique (a : Tile) (c : ℕ) : Unique (cell "smem" a c) :=
  fun _ _ _ _ _ h g => (h.unique g).2

theorem global_unique (a : Tile) (k c : ℕ) : Unique (globalCell a k c) :=
  fun _ hi _ hj _ h g => (a.unique hi hj (piece.unique h g)).2

theorem member8 (hj : j < 256) (h : written (eight F j) l) : group F l := by
  obtain ⟨r,hr,f⟩ := mapped_range.mp h
  exact ⟨_,pid8_lt ⟨j,hj⟩ hr,f⟩

theorem cover8 (F : ℕ → WriteSet) (l : Loc) :
    group F l ↔ ∃ j : Fin 256, written (eight F j) l := by
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨⟨i%256,by omega⟩,mapped_range.mpr ⟨i/256,by omega,?_⟩⟩
    change F (i%256 + 256*(i/256)) l
    rwa [Nat.mod_add_div]
  · rintro ⟨j,h⟩;exact member8 j.isLt h

theorem Unique.lane (f : Unique F) (hi : i < 256) (hj : j < 256)
    (a : written (eight F i) l) (b : written (eight F j) l) : i = j := by
  obtain ⟨r,hr,h⟩ := mapped_range.mp a
  obtain ⟨s,hs,g⟩ := mapped_range.mp b
  have eq := f _ (pid8_lt ⟨i,hi⟩ hr) _ (pid8_lt ⟨j,hj⟩ hs) l h g
  change i + 256*r = j + 256*s at eq
  omega

section
variable {n : ℕ} {P : Machine (Threads n)} {y : State (Threads n)} {c : Fin n}
    {pc last : ℕ} {ρ σ : Coop.Regs n} {R : WriteSet} {N : Mem} {C : List PInstr}

theorem together (geom : Geometry P) (code : ∀ t, (P.env t).code = C)
    (cut : C[last]? = some (none,.bar (.imm 0) (.imm 0) .sync))
    (unique : Unique F) (free : ∀ l, group F l → ¬R l)
    (before : At c y pc ρ)
    (localRun : ∀ (t : Threads n) (s : Thread), blockOf c t → Abs s pc (ρ t) →
      ∃ z, Lane P t R y.mem N s z (written (eight F t.2)) ∧ Abs z last (σ t)) :
    ∃ z, Spec P (blockOf c) 2 R (group F) y z ∧ z.mem = N ∧ At c z last σ := by
  have run (i : Fin 256) := localRun (c,i) _ rfl (before _ rfl)
  choose r go post using run
  let z : State (Threads n) := ⟨fun t => r t.2,N⟩
  have stop : At c z last σ := by
    rintro ⟨d,i⟩ (rfl : d = c)
    exact post i
  have ready := stop.cta code cut
  refine ⟨z,blockLanes geom (fun _ => R) (fun t => written (eight F t.2))
    (fun _ _ _ => id) ?_ ?_ ?_ (fun t ht => .inr ⟨.cta,by decide,(ready t ht).2⟩),rfl,stop⟩
  · intro l
    rw [cover8]
    exact ⟨fun ⟨j,hj⟩ => ⟨(c,j),rfl,hj⟩,fun ⟨t,_,ht⟩ => ⟨t.2,ht⟩⟩
  · intro t u ht hu l ft fu
    exact Prod.ext (Eq.trans ht (Eq.symm hu)) (Fin.ext
      (unique.lane t.2.isLt u.2.isLt ft (fu.resolve_left (free l (member8 t.2.isLt ft)))))
  · rintro ⟨d,i⟩ (rfl : d = c)
    exact go i

theorem noWrites (geom : Geometry P) (code : ∀ t, (P.env t).code = C)
    (cut : C[last]? = some (none,.bar (.imm 0) (.imm 0) .sync))
    (before : At c y pc ρ)
    (localRun : ∀ (t : Threads n) (s : Thread), blockOf c t → Abs s pc (ρ t) →
      ∃ z, Lane P t R y.mem y.mem s z blank ∧ Abs z last (σ t)) :
    ∃ z, Spec P (blockOf c) 2 R blank y z ∧ z.mem = y.mem ∧ At c z last σ := by
  have run (i : Fin 256) := localRun (c,i) _ rfl (before _ rfl)
  choose r go post using run
  let z : State (Threads n) := ⟨fun t => r t.2,y.mem⟩
  have stop : At c z last σ := by
    rintro ⟨d,i⟩ (rfl : d = c)
    exact post i
  have ready := stop.cta code cut
  refine ⟨z,blockLanes geom (fun _ => R) (fun _ => blank) (fun _ _ _ => id)
    (fun _ => ⟨fun h => h.elim,fun ⟨_,_,h⟩ => h.elim⟩)
    (fun _ _ _ _ _ h => h.elim) ?_
    (fun t ht => .inr ⟨.cta,by decide,(ready t ht).2⟩),rfl,stop⟩
  rintro ⟨d,i⟩ (rfl : d = c)
  exact go i

end

end SigabaNeo.Lattices.GPU.Switching
