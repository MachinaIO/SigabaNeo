import SigabaNeoStd.Lattices.GPU.Run.Switching.Output
import SigabaNeoStd.Lattices.GPU.Run.Switching.Fetch

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


open Coop

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! The first and second phases write scratch. Phase three reads scratch
and writes the output. Phase four can read the same strip it writes.
Shared locations always belong to a single block. -/


def permitted (a : Tile) (k b : ℕ) (l : Loc) :=
  strip a k b l ∨ (k = 6 ∧ ∃ d, strip .column 3 d l)

inductive Conforms : Tile → ℕ → ℕ → Route → Prop
  | idle : Conforms a k b .idle
  | direct : Conforms .line k b .direct
  | through {r : WriteSet} (ok : ∀ l, r l → permitted a k b l) :
    Conforms a k b (.through a r)

variable {a : Tile} {k b : ℕ} {l : Loc} {q : Route}

def owns (a : Tile) (k b : ℕ) (l : Loc) := space "smem" b l ∨ strip a k b l

theorem Conforms.writes (h : Conforms a k b q) (hw : q.write k b l) : owns a k b l := by
  cases h with
  | idle => exact hw.elim
  | direct => exact Or.inr hw
  | through => exact hw.imp region.space id

theorem Conforms.reads (h : Conforms a k b q) (hr : q.read b l) :
    ro 1 l ∨ space "smem" b l ∨ permitted a k b l := by
  cases h with
  | idle | direct => exact Or.inl hr
  | through ok =>
    rcases hr with (r|aux)|(r|s)
    · exact Or.inl r
    · exact Or.inr (Or.inr (ok _ aux))
    · exact Or.inl r
    · exact Or.inr (Or.inl (region.space s))

theorem strip.noStatus (h : strip a k b l) (hk : k ≠ 5) : ¬stat l := by
  obtain ⟨_,rfl⟩ := h.onHeap
  rintro ⟨_,_,e⟩
  exact hk (Loc.heap.inj e).1

theorem owns.safe (D : Device p P x L) (w : isWritableAllocIdx 1 k = true)
    (h : owns a k b l) : writable P 1 l := by
  rcases h with ⟨_,rfl⟩|g
  · exact D.space _ _
  · obtain ⟨_,rfl⟩ := g.onHeap
    exact w

theorem owns.free (h : owns a k b l) (w : isWritableAllocIdx 1 k = true) : ¬ro 1 l :=
  h.elim space.free (fun g z => strip.free (d := b) g w (.inl z))

theorem owns.owner {d : ℕ} (u : owns a k b l) (v : owns a k d l) : b = d := by
  rcases u with u|u <;> rcases v with v|v
  · exact u.unique v
  · exact (v.heap _ u).elim
  · exact (u.heap _ v).elim
  · exact u.apart v

theorem separation (D : Device p P x L) (w : isWritableAllocIdx 1 k = true)
    (hk : k ≠ 5) {routes : Fin p.grid → Route}
    (h : ∀ c : Fin p.grid, Conforms a k c (routes c)) :
    Separate P 1 (fun c => (routes c).read c) (fun c => (routes c).write k c) := by
  constructor
  · exact fun c _ hw => owns.safe D w ((h c).writes hw)
  · intro c l access
    rcases access with r|u
    · rcases (h c).reads r with ro'|s|g|⟨_,d,e⟩
      · rintro ⟨_,_,rfl⟩;exact Bool.noConfusion (show true = false from ro')
      · exact s.heap
      · exact g.noStatus hk
      · exact e.noStatus (by decide)
    · exact ((h c).writes u).elim (fun s => s.heap) (fun g => g.noStatus hk)
  · intro c d l wc xd
    have own := (h c).writes wc
    apply Fin.ext
    rcases xd with r|g
    · rcases (h d).reads r with ro'|s|g|⟨eq,e,j⟩
      · exact (own.free w ro').elim
      · exact own.owner (.inl s)
      · exact own.owner (.inr g)
      · subst k
        rcases own with s|z
        · exact (j.heap _ s).elim
        obtain ⟨_,rfl⟩ := z.onHeap
        obtain ⟨_,he⟩ := j.onHeap
        cases he
    · exact own.owner ((h d).writes g)

theorem firstFits (c : Fin p.grid) : Conforms .line 3 c (firstRoute p c) := by
  unfold firstRoute
  split
  · exact .through (fun _ h => h.elim)
  · exact .idle

theorem secondFits (c : Fin p.grid) : Conforms .column 3 c (secondRoute p c) := by
  unfold secondRoute
  split
  · exact .through (fun _ => Or.inl)
  · exact .idle

theorem fourthFits (c : Fin p.grid) : Conforms .line 6 c (fourthRoute p c) := by
  unfold fourthRoute
  split
  · exact .direct
  · exact .through (fun _ => Or.inl)

end SigabaNeo.Lattices.GPU.Switching
