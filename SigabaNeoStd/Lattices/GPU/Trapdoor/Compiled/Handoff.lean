import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# A contiguous array seen by two launches

The host can supply a pointer inside a larger allocation. The boundary
records the device address and the actual bytes at each view, independently
of the allocation indices assigned by the launch descriptors.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Buffer
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Feeds (src : Buffer) (M : Mem) (dst : Buffer) (N : Mem) (w n : ℕ)
    (first offset : ℕ) : Prop where
  address : src.addr + w*first = dst.addr + w*offset
  data : ∀ i < n, ∀ j < w, N (.heap dst.slot (dst.offset+w*(offset+i)+j)) =
    M (.heap src.slot (src.offset+w*(first+i)+j))

variable {src dst : Buffer} {M N : Mem} {w n first offset i v : ℕ}

theorem Feeds.read (h : src.Feeds M dst N w n first offset) (hi : i < n)
    (read : src.initialized M w (first+i) v) :
    dst.initialized N w (offset+i) v :=
  ⟨read.1,fun j hj => (h.data i hi j hj).trans (read.2 j hj)⟩

theorem Feeds.atZero (h : src.Feeds M dst N w n 0 0) (hi : i < n)
    (read : src.initialized M w i v) :
    dst.initialized N w i v := by
  have pre : src.initialized M w (0+i) v := by rw [Nat.zero_add]; exact read
  simpa only [Nat.zero_add] using h.read hi pre

theorem Feeds.tail (h : src.Feeds M dst N w n first 0) (hi : i < n)
    (read : src.initialized M w (first+i) v) :
    dst.initialized N w i v := by
  simpa only [Nat.zero_add] using h.read hi read

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Buffer
