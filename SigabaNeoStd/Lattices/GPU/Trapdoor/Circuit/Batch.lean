import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Edit

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store PtxSym
variable {C : Context} {u : Buffers} {w n m k : ℕ}

/-- Compile each public row once. Its fields can then feed any number of
writes and the concurrent status reduction. -/
def rows (u : Buffers) (x : Frame u C) (n : ℕ) (a : ℕ → Word C w)
    (f : {D : Context} → Ram D → (ℕ → Word D w) → Word D m) :=
  x.share (Word.collectBlocks a n) fun y z ↦ f (wires u y) (fun i ↦ z.slice (w*i) w)

theorem rows_eq (x : Frame u C) (a : ℕ → Word C w)
    (f : {D : Context} → Ram D → (ℕ → Word D w) → Word D m)
    (r : C.Input) (P : BitVec m → Prop)
    (h : ∀ {D : Context} (s : D.Input) (y : Ram D) (b : ℕ → Word D w),
      y.read s = view u (x.bits r) → (∀ i < n, (b i).bits s = (a i).bits r) →
      P ((f y b).bits s)) :
    P ((rows u x n a f).bits r) := by
  apply shared x _ _ _ P
  intro D s y z hy hz
  apply h s
  · rw [read_wires,hy]
  · intro i hi
    rw [Word.bits_slice,hz]
    exact Word.blockAt_collect _ _ _ hi

theorem worst_congr (seed : NatWire C) (report : Runtime.Bus C) (n : ℕ) (r : C.Input)
    (a : ℕ) (f : ℕ → ℕ) (ha : seed.read r = a) (hr : ∀ i < n, (report i).read r = f i) :
    (worst seed report n).read r = Block.Word.worst a n f := by
  rw [worst_eq,ha,Block.Word.worst,Block.Word.worst]
  congr 1
  exact Finset.sup_congr rfl fun i hi ↦ hr i (Finset.mem_range.mp hi)

/-- Packed elements, least significant first. -/
def block (w : ℕ) (a : Word C m) (i : ℕ) := a.slice (w*i) w

theorem block_eq {x : Word C (w*n)} {r : C.Input} {f : ℕ → BitVec w}
    (h : x.bits r = Unsigned.pack n f) (i : ℕ) (hi : i < n) :
    (block w x i).bits r = f i := by
  rw [block,Word.bits_slice,h]
  exact blockAt_pack _ _ hi

theorem collect_eq (x : ℕ → Word C w) (r : C.Input) (f : ℕ → BitVec w)
    (h : ∀ i < n, (x i).bits r = f i) :
    (Word.collectBlocks x n).bits r = Unsigned.pack n f := by
  apply block_ext
  intro i hi
  rw [Word.blockAt_collect _ _ _ hi,blockAt_pack _ _ hi,h i hi]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
