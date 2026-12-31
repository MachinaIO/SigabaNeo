import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixSeparate

/-!
# Shared partial sums and the image of the global output

Each block reads its own partial sums after the barrier. The global
image is specified only where a lane actually writes a byte.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

namespace Job

variable {b : Job} {v : Values}

variable {c : b.BlockId} {t : b.ThreadId} {f : Cells} {M : Mem}

/-- Block coordinates and the two components of a thread index. -/
def work (b : Job) (v : Values) (d r l : ℕ) :=
  let z := d / (16*(b.rows*b.cols))
  let p := d / 16 % (b.rows*b.cols)
  b.partValue v z (p/b.cols) (p%b.cols) (d%16*64+l) r

def scratch (b : Job) (v : Values) (c : b.BlockId) :=
  fill c.val (b.work v c.val) b.prog.init

theorem scratch_at (ht : t.1 = c) {i : ℕ} (hi : i < 4) :
    Holds t.1.val i (lane t) (b.partValue v (limb t) (row t) (col t) (word t) i)
      (b.scratch v c) := by
  subst c
  exact fill_holds (value := b.work v t.1.val) b.prog.init hi (lane_lt t)

theorem scratch_other {l : Loc} (hl : ¬allSlots c.val l) :
    b.scratch v c l = b.prog.init l := fill_other _ hl

/-- The index in the output struct is a little-endian byte number. -/
def writer (b : Job) (l : Loc) (a : b.ThreadId × ℕ) : Prop :=
  let p := b.dst.buf (limb a.1)
  term a.1 = 0 ∧ a.2 < 4 ∧ l = .heap p.slot (p.offset + 4*b.offset a.1 + a.2)

theorem writer.store {l : Loc} {a : b.ThreadId × ℕ} (h : b.writer l a) : b.store a.1 l :=
  ⟨h.1,a.2,h.2⟩

theorem writer_unique (sep : b.Separate) {l : Loc} {a a' : b.ThreadId × ℕ}
    (h : b.writer l a) (h' : b.writer l a') : a = a' := by
  obtain ⟨t,j⟩ := a
  obtain ⟨u,k⟩ := a'
  have eq : t = u := store_unique sep h.store h'.store
  subst u
  exact Prod.ext rfl (Nat.add_left_cancel (Loc.heap.inj (h.2.2.symm.trans h'.2.2)).2)

/-- The witness selects the unique owner of this byte. -/
noncomputable def bytesAt (b : Job) (f : Cells) (l : Loc) : Val := by
  classical
  exact if h : ∃ a, b.writer l a then
    let (t,j) := h.choose
    .num (bits (f (limb t) (row t) (col t) (word t)) (8*j) 8)
  else .leftover

noncomputable def image (b : Job) (v : Values) (f : Cells) :=
  fillAll (b.work v) (b.bytesAt f)

theorem scratch_image {l : Loc} (h : allSlots c.val l) :
    b.scratch v c l = b.image v f l := by
  obtain ⟨k,hk,rfl⟩ := h
  simp [scratch,image,fill,fillAll,sharedLoc,hk]

theorem image_output (sep : b.Separate) (ht : term t = 0)
    (hf : f (limb t) (row t) (col t) (word t) < 2^32) :
    (b.dst.buf (limb t)).initialized (b.image v f) 4 (b.offset t)
      (f (limb t) (row t) (col t) (word t)) := by
  refine ⟨hf,fun j hj => ?_⟩
  let p := b.dst.buf (limb t)
  let l := Loc.heap p.slot (p.offset + 4*b.offset t + j)
  have actual : b.writer l (t,j) := ⟨ht,hj,rfl⟩
  have owner : ∃ a, b.writer l a := ⟨_,actual⟩
  change b.bytesAt f l = _
  rw [bytesAt,dite_eq_left owner,writer_unique sep owner.choose_spec actual]

def visible (b : Job) (l : Loc) : Prop := ∃ c, b.writes c l

theorem output (sep : b.Separate) (ok : ∀ l, b.visible l → M l = b.image v f l)
    (z : Fin b.count) (i : Fin b.rows) (j : Fin b.cols) (k : Fin 1024)
    (hf : f z i j k < 2^32) :
    (b.dst.buf z).initialized M 4 ((i.val*b.cols+j.val)*1024+k.val) (f z i j k) := by
  let t : b.ThreadId := owner z i j k 0
  have ht : term t = 0 := owner_term z i j k 0
  have finish : (b.dst.buf (limb t)).initialized M 4 (b.offset t)
      (f (limb t) (row t) (col t) (word t)) := by
    have init := image_output (v := v) (f := f) sep ht (by simpa [t] using hf)
    refine ⟨init.1,fun n hn => ?_⟩
    exact (ok _ ⟨t.1,.inr ⟨t,rfl,ht,n,hn,rfl⟩⟩).trans (init.2 n hn)
  simpa [offset,t,Nat.mul_comm b.cols] using finish

end Job

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
