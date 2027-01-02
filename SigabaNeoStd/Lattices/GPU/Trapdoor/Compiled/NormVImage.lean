import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVScale
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpPass
import SigabaNeoStd.GPU.PTX.Block.Coordinates

/-! # The global writes and each successive shared reduction image -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}


def passes (s : Shape) := if s.components = 1 then 1 else 3

def row (s : Shape) (f g : ℕ → ℕ) (j c : ℕ) : ℕ → ℤ :=
  let a := low s f g c
  let b := high s f g c
  if j = 0 then sq a else if j = 1 then cross a b else sq b

def value (s : Shape) (f g : ℕ → ℕ) (i : ℕ) :=
  Reduction.block (row s f g (i/s.tiles) (i%s.tiles))

def heapImage (s : Shape) (M : Mem) (f g : ℕ → ℕ) :=
  writeArray (writeArray M 3 s.v s.cells (sample s f g))
    3 (origin s) (s.tiles*passes s) (value s f g)

def memoryAt (s : Shape) (M : Mem) (f g : ℕ → ℕ) (j : ℕ) :=
  install (count s) (row s f g j) (heapImage s M f g)

def after (s : Shape) (M : Mem) (f g : ℕ → ℕ) := memoryAt s M f g (passes s-1)

def partialAt (s : Shape) (j c : ℕ) := bytes 3 (location s (s.tiles*j+c)) 16

def writes (s : Shape) (j : ℕ) (t : Lanes s) := leader (partialAt s j t.1) t

def outputs (s : Shape) (c : Fin (count s)) (l : Loc) :=
  ∃ j < passes s, partialAt s j c l

theorem passes_le (s : Shape) : passes s ≤ planes := by unfold passes; split <;> decide

theorem row_lt (hj : j < passes s) (c : Fin (count s)) : s.tiles*j+c.val < planes*s.tiles := by
  rw [Nat.mul_comm planes]
  exact Coordinates.bound (tile_lt c) (hj.trans_le (passes_le s))

theorem vector : image s (memoryAt s M f g j) (sample s f g) := by
  intro i hi
  refine agreePair (writeArray_at (M:=M) (v:=sample s f g) hi) ?_
  rintro _ ⟨k,hk,rfl⟩
  symm
  change heapImage s M f g (.heap 3 (s.v+16*i+k)) = _
  unfold heapImage
  refine writeArray_frame ?_
  rintro p _ ⟨b,hb,e⟩
  have := (Loc.heap.inj e).2
  unfold origin Shape.drawBytes Shape.drawStatus at this
  omega

theorem posted (hj : j < passes s) (c : Fin (count s)) :
    signedPair (memoryAt s M f g i) 3 (location s (s.tiles*j+c.val))
      (Reduction.block (row s f g j c)) := by
  have eq : value s f g (s.tiles*j+c.val) = Reduction.block (row s f g j c) := by
    rw [value,Coordinates.high (tile_lt c),Coordinates.low (tile_lt c)]
  rw [← eq]
  refine agreePair (M:=heapImage s M f g) (writeArray_at (Coordinates.bound (tile_lt c) hj)) ?_
  rintro _ ⟨_,_,rfl⟩
  rfl

theorem snapshot (c : Fin (count s)) :
    Snapshot c (row s f g j c) (memoryAt s M f g j) :=
  installed _ _ c

theorem issued_eq (c : Fin (count s)) : issued (writes s j) c = partialAt s j c := by
  funext l
  apply propext
  constructor
  · rintro ⟨t,ht,h⟩
    rw [← show t.1 = c from ht]
    exact (only_leader h).2
  · exact fun h => ⟨(c,0),rfl,by simpa [writes,leader] using h⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
