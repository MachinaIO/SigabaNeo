import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixJob

/-!
# Disjoint accesses of the raw product launch

The partial sums of a block live in its shared array, the factors and the output
live on the heap, and the scalar arguments are parameter bytes. These three kinds
of location never meet. On the heap, separate operands keep every output word away
from the factors, and each output word has one storing thread. An addend may share
bytes with the output only as the same word of the same limb, which the storing
thread itself reads.

The statements have the shape of the side conditions of `Choice.cta` and of the
partition of `Run.parallel`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

variable {b : Job} {l : Loc}

/-! ## Kinds of location -/

private theorem heap_args {p : Buffer} {w i : ℕ} (h : p.field w i l) : ¬Sum.argsOnly l := by
  obtain ⟨_,_,rfl⟩ := h
  exact fun a => a

private theorem heap_slots {p : Buffer} {w i d : ℕ} (h : p.field w i l) : ¬allSlots d l := by
  obtain ⟨_,_,rfl⟩ := h
  exact fun a => a.no_heap rfl

private theorem slots_args {d : ℕ} (h : allSlots d l) : ¬Sum.argsOnly l := by
  obtain ⟨_,_,rfl⟩ := h
  exact fun a => a

private theorem slots_factors {d : ℕ} (h : allSlots d l) : ¬b.factors l := by
  rintro ⟨_,_,⟨_,_,f⟩|⟨_,_,f⟩⟩
  · exact heap_slots f h
  · exact heap_slots f h

/-- No byte of a shared array is read before the barrier from another space. -/
theorem slots_read {d : ℕ} (h : allSlots d l) : ¬b.read l :=
  fun r => r.elim (slots_args h) (slots_factors h)

/-! ## Output words -/

theorem offset_lt (t : b.ThreadId) : b.offset t < b.rows*b.cols*1024 := by
  have hp := Nat.mul_le_mul_right 1024 (Nat.succ_le_of_lt (poly_lt t))
  have hw := word_lt t
  unfold offset
  omega

/-- The word that a thread stores lies in the destination of its limb. -/
theorem store.used {t : b.ThreadId} (w : b.store t l) : b.dst.used b.rows b.cols (limb t) l :=
  ⟨_,b.offset_lt t,w.2⟩

/-- The word that a thread adds lies in the addend of its limb. -/
theorem extra.used {t : b.ThreadId} (w : b.extra t l) : b.add.used b.rows b.cols (limb t) l :=
  ⟨_,b.offset_lt t,w.2.2⟩

/-- Threads of term zero with the same limb and the same output word are equal. -/
private theorem same {i j : b.ThreadId} (hi : term i = 0) (hj : term j = 0)
    (hl : limb i = limb j) (ho : b.offset i = b.offset j) : i = j := by
  have hw := word_lt i
  have hw' := word_lt j
  unfold offset at ho
  exact unique hl (by omega) (by omega) (hi.trans hj.symm)

/-- A byte of the output has one storing thread. -/
theorem store_unique (sep : b.Separate) {i j : b.ThreadId} (w : b.store i l)
    (w' : b.store j l) : i = j := by
  have hl := sep.limbs _ (limb_lt i) _ (limb_lt j) l w.used w'.used
  have f := w'.2
  rw [← hl] at f
  exact same w.1 w'.1 hl (Buffer.unique w.2 f)

/-- The shared array of a block holds no output byte. -/
theorem shared_free {c : b.BlockId} (s : allSlots c.val l) (o : b.outputs c l) : False := by
  obtain ⟨_,_,w⟩ := o
  exact heap_slots w.2 s

/-- The word that a thread publishes before the barrier is not an input of the launch. -/
theorem free {t : b.ThreadId} (w : Product.owned t l) : ¬b.read l :=
  slots_read w.all

/-! ## The side conditions of the launch -/

/-- After the barrier a stored byte is read or stored only by its own thread. -/
theorem Separate.apart (sep : b.Separate) (i j : b.ThreadId) (l : Loc) (w : b.store i l)
    (r : b.afterReads j l ∨ b.store j l) : i = j := by
  rcases r with (a|s|e)|w'
  · exact (heap_args w.2 a).elim
  · exact (heap_slots w.2 s).elim
  · obtain ⟨hl,hb⟩ := sep.addend e.1 _ (limb_lt i) _ (limb_lt j) l w.used e.used
    have f := e.2.2
    rw [← hb] at f
    exact same w.1 e.2.1 hl (Buffer.unique w.2 f)
  · exact store_unique sep w w'

/-- A byte that a block writes is read or written by no other block. -/
theorem Separate.conflict (sep : b.Separate) (c d : b.BlockId) (l : Loc) (w : b.writes c l)
    (r : b.reads d l ∨ b.writes d l) : c = d := by
  rcases w with s|⟨t,rfl,w⟩
  · rcases r with (r|s'|⟨_,_,e⟩)|s'|⟨_,_,w'⟩
    · exact (slots_read s r).elim
    · exact Fin.ext (s.block s')
    · exact (heap_slots e.2.2 s).elim
    · exact Fin.ext (s.block s')
    · exact (heap_slots w'.2 s).elim
  · rcases r with ((a|f)|s|⟨u,rfl,e⟩)|s|⟨u,rfl,w'⟩
    · exact (heap_args w.2 a).elim
    · exact (sep.source _ (limb_lt t) l w.used f).elim
    · exact (heap_slots w.2 s).elim
    · exact congrArg Prod.fst (sep.apart t u l w (.inl (.inr (.inr e))))
    · exact (heap_slots w.2 s).elim
    · exact congrArg Prod.fst (store_unique sep w w')

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job
