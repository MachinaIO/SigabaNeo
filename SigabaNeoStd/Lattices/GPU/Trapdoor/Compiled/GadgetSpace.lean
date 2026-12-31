import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatus
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw

/-!
# The memory footprint of a lane of `gadget_kernel`

Every lane reads the parameters, the coins, the target and the proposal. It
owns the two local frames of its scalar samplers. The first lane of a
coefficient also owns the residues and the words of `out->x` of its 31 rows.

* The bytes that two active lanes own are disjoint, also between coefficients.
* No lane owns a byte that another lane reads.
* The status word of the output is neither owned nor read as ordinary memory.

The statements hold for every launch whose work and output buffers lie in
allocations other than those of the inputs and of each other.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Space
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id coeff lane Active)
open Scalar

variable {p : Params} {t u : Id p} {l : Loc}

/-- The buffers that the kernel writes lie in allocations of their own. -/
structure Separate (p : Params) : Prop where
  work_out : p.work.slot ≠ p.out.slot
  work_target : p.work.slot ≠ p.target.slot
  work_draw : p.work.slot ≠ p.draw.slot
  work_coins : p.work.slot ≠ p.coins.slot
  out_target : p.out.slot ≠ p.target.slot
  out_draw : p.out.slot ≠ p.draw.slot
  out_coins : p.out.slot ≠ p.coins.slot

/-- Bytes that every lane may read: the parameters, the coins, the target and the
32-bit and 64-bit words of the proposal. -/
def common (p : Params) : WriteSet := fun l =>
  (∃ name b, l = .byte name none b) ∨ (∃ i, p.coins.field 8 i l) ∨
    (∃ i, p.target.field 4 i l) ∨ (∃ i, p.draw.field 4 i l) ∨ (∃ i, p.draw.field 8 i l)

/-- The two local frames of the scalar samplers of a lane. -/
def scratch (t : Id p) : WriteSet := fun l =>
  Depot.whole Resolve.gadgetA.f t l ∨ Depot.whole Resolve.gadgetB.f t l

/-- The residues and the words of `out->x` that the first lane of a coefficient stores. -/
def published (t : Id p) : WriteSet := fun l => lane t = 0 ∧ Post.both t l

/-- Bytes that a lane may write. -/
def own (t : Id p) : WriteSet := fun l => scratch t l ∨ published t l

/-- Bytes that a lane may read. -/
def read (t : Id p) : WriteSet := fun l => common p l ∨ own t l

/-- A byte of two buffers in different allocations does not exist. -/
private theorem cross {a b : Buffer} {w v i j : ℕ} (ne : a.slot ≠ b.slot)
    (ha : a.field w i l) (hb : b.field v j l) : False :=
  Buffer.apart hb (Buffer.disjoint ne ha)

private theorem heap {a : Buffer} {w i : ℕ} (h : a.field w i l) : ∃ b, l = .heap a.slot b := by
  obtain ⟨j,_,rfl⟩ := h
  exact ⟨_,rfl⟩

private theorem scratch_private (h : scratch t l) : Depot.Private l :=
  h.elim Depot.region.private Depot.region.private

/-- The bytes of the rows lie in the work buffer or in the output. -/
private theorem published_buffer (h : published t l) :
    (∃ i, p.work.field 4 i l) ∨ ∃ i, p.out.field 8 i l := by
  obtain ⟨_,_,_,h | h⟩ := h
  · exact .inl ⟨_,h⟩
  · exact .inr ⟨_,h⟩

/-- The inputs share no byte with the work buffer or with the output. -/
private theorem common_buffer (sep : Separate p)
    (h : (∃ i, p.work.field 4 i l) ∨ ∃ i, p.out.field 8 i l) : ¬common p l := by
  rintro (⟨_,_,e⟩ | ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩)
  · rcases h with ⟨_,h⟩ | ⟨_,h⟩ <;>
    · obtain ⟨_,rfl⟩ := heap h
      cases e
  · exact h.elim (fun ⟨_,h⟩ => cross sep.work_coins h c) (fun ⟨_,h⟩ => cross sep.out_coins h c)
  · exact h.elim (fun ⟨_,h⟩ => cross sep.work_target h c)
      (fun ⟨_,h⟩ => cross sep.out_target h c)
  · exact h.elim (fun ⟨_,h⟩ => cross sep.work_draw h c) (fun ⟨_,h⟩ => cross sep.out_draw h c)
  · exact h.elim (fun ⟨_,h⟩ => cross sep.work_draw h c) (fun ⟨_,h⟩ => cross sep.out_draw h c)

/-- Private memory is no byte that every lane may read. -/
private theorem common_private (h : Depot.Private l) : ¬common p l := by
  rintro (⟨_,_,e⟩ | ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩)
  · exact h.param _ _ e
  all_goals exact Buffer.apart c (h.outside _)

private theorem published_private (h : Depot.Private l) : ¬published t l := by
  intro e
  rcases published_buffer e with ⟨_,c⟩ | ⟨_,c⟩ <;> exact Buffer.apart c (h.outside _)

/-- The first lanes of two coefficients store different rows. -/
private theorem published_unique (sep : Separate p) (at_ : Active t) (au : Active u)
    (ht : published t l) (hu : published u l) : t = u := by
  obtain ⟨lt,i,_,ht⟩ := ht
  obtain ⟨lu,j,_,hu⟩ := hu
  refine Entry.coeff_unique ?_ (lt.trans lu.symm)
  rcases ht with ht | ht <;> rcases hu with hu | hu
  · exact (Post.unique at_ au ht hu).1
  · exact (cross sep.work_out ht hu).elim
  · exact (cross sep.work_out hu ht).elim
  · exact (Row.word_unique at_ au ht hu).1

/-- A lane owns no byte that every lane may read. -/
theorem Separate.disjoint (sep : Separate p) (l : Loc) (h : own t l) : ¬common p l :=
  h.elim (fun s => common_private (scratch_private s))
    (fun s => common_buffer sep (published_buffer s))

/-- Two active lanes that share a byte which one of them owns coincide, also
when they serve different coefficients. -/
theorem Separate.free (sep : Separate p) (at_ : Active t) (au : Active u) (l : Loc)
    (h : own t l) (r : read u l ∨ own u l) : t = u := by
  have r : own u l := by
    rcases r with (c | r) | r
    · exact (sep.disjoint l h c).elim
    · exact r
    · exact r
  rcases h with h | h <;> rcases r with r | r
  · exact h.elim (fun a => r.elim (Depot.whole.thread a) (Depot.whole.thread a))
      (fun a => r.elim (Depot.whole.thread a) (Depot.whole.thread a))
  · exact (published_private (scratch_private h) r).elim
  · exact (published_private (scratch_private r) h).elim
  · exact published_unique sep at_ au h r

/-- An active lane owns no byte of the status word of the output. -/
theorem Separate.sep (sep : Separate p) (at_ : Active t) (l : Loc) (h : own t l) :
    ¬(Status.status p).owns l := by
  rw [Status.status_owns]
  intro s
  rcases h with h | ⟨_,i,hi,h | h⟩
  · exact Buffer.apart s ((scratch_private h).outside _)
  · exact cross sep.work_out h s
  · obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨b,hb,e⟩ := s
    have e := (Loc.heap.inj e).2
    unfold Active Entry.degree at at_
    unfold Row.count at hi
    unfold Row.word Entry.rows Status.outIndex at e
    omega

/-- No active lane reads the status word of the output as ordinary memory. -/
theorem Separate.apart (sep : Separate p) (at_ : Active t) (l : Loc)
    (s : (Status.status p).owns l) : ¬read t l := by
  rintro (c | h)
  · rw [Status.status_owns] at s
    rcases c with ⟨_,_,e⟩ | ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩
    · obtain ⟨_,rfl⟩ := heap s
      cases e
    · exact cross sep.out_coins s c
    · exact cross sep.out_target s c
    · exact cross sep.out_draw s c
    · exact cross sep.out_draw s c
  · exact sep.sep at_ l h s

/-- The local frame of either scalar draw is scratch memory of its lane. -/
theorem frame (d : Sampling.Draw) (l : Loc) (h : Depot.whole d.frame t l) : scratch t l := by
  cases d with
  | lift v => exact .inl h
  | digit i x hi hx => exact .inr h

/-- The first lane of a coefficient may read every byte that its output loop reads. -/
theorem source (h : lane t = 0) (l : Loc) (s : Post.source t l) : read t l := by
  obtain ⟨i,hi,s | s⟩ := s
  · exact .inr (.inr ⟨h,i,hi,.inr s⟩)
  · exact .inl (.inr (.inr (.inr (.inr ⟨_,s⟩))))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Space
