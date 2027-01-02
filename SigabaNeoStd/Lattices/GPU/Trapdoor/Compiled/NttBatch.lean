import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPlan
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PackedView

/-! # Selecting the source, destination and twiddle records of one block -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


set_option exponentiation.threshold 20000

namespace Plan

variable (b : Plan)

def view (l : Launch.Limb) (p : ℕ) :=
  Launch.view b.n b.w p b.polys 1 l.index l.p b.step
def sources := Launch.views (b.limbs.map fun l => b.view l l.src)
def targets := Launch.views (b.limbs.map fun l => b.view l l.dst)
def ptrs (k : ℕ) :=
  pack 64 (b.limbs.map fun l => b.addr.key+b.cfg.roots l.index b.inv + 8*k)
def pointerList := [b.ptrs 0,b.ptrs b.n,b.ptrs (2*b.n),b.ptrs (2*b.n+1)]

theorem components : b.packed =
    b.sources+2^(8*768)*(b.targets+2^(8*768)*pack 1024 b.pointerList) := by
  simp only [packed,Launch.batch,sources,targets,view,pointerList,ptrs,List.map_map,Function.comp_def]

variable {b} {d : Job} {c : b.Index} {heap : List Alloc} {e : Env Reg Loc} {M : Mem}

theorem Valid.sources_lt (h : b.Valid) : b.sources < 2^(8*768) := by
  change _ < 256^768
  exact Launch.views_lt (by simpa using h.shape.2.2)

theorem Valid.targets_lt (h : b.Valid) : b.targets < 2^(8*768) := by
  change _ < 256^768
  exact Launch.views_lt (by simpa using h.shape.2.2)

theorem Valid.src_view (h : b.Valid) (c : b.Index) :
    Slice b.packed (48*b.z c) 48 (b.view (b.limb c) (b.limb c).src) := by
  have v : Slice b.sources (48*b.z c) 48 (b.view (b.limb c) (b.limb c).src) :=
    Slice.map 48 (fun l : Launch.Limb => b.view l l.src) ⟨0,0,0,0⟩
      (h.z_lt c) (Slice.view_lt ..)
  have hz : b.z c < 16 := (h.z_lt c).trans_le h.shape.2.2
  rw [components]
  simpa only [Nat.zero_add] using (Slice.first (y:=b.targets+2^(8*768)*pack 1024 b.pointerList)
    h.sources_lt).field (by omega : 48*b.z c + 48 ≤ 768) v

theorem Valid.dst_view (h : b.Valid) (c : b.Index) :
    Slice b.packed (768+48*b.z c) 48 (b.view (b.limb c) (b.limb c).dst) := by
  have v : Slice b.targets (48*b.z c) 48 (b.view (b.limb c) (b.limb c).dst) :=
    Slice.map 48 (fun l : Launch.Limb => b.view l l.dst) ⟨0,0,0,0⟩
      (h.z_lt c) (Slice.view_lt ..)
  have hz : b.z c < 16 := (h.z_lt c).trans_le h.shape.2.2
  rw [components]
  refine Slice.tail h.sources_lt ?_
  simpa only [Nat.zero_add] using (Slice.first (y:=pack 1024 b.pointerList)
    h.targets_lt).field (by omega : 48*b.z c + 48 ≤ 768) v

theorem Valid.ptrs_lt (h : b.Valid) (k : ℕ) : b.ptrs k < 2^(8*128) := by
  apply lt_of_lt_of_le (pack_lt ..)
  rw [List.length_map]
  exact Nat.pow_le_pow_right (by decide) (by have := h.shape.2.2; omega)

theorem Valid.pointer (h : b.Valid) {i k : ℕ} (v : b.pointerList.getD i 0 = b.ptrs k)
    (c : b.Index) (lt : b.table c+8*k < 2^64) :
    Slice b.packed (1536+128*i+8*b.z c) 8 (b.table c+8*k) := by
  have outer : Slice (pack 1024 b.pointerList) (128*i) 128 (b.ptrs k) := by
    have z := Slice.packed 128 b.pointerList i
    rwa [v,Nat.mod_eq_of_lt (h.ptrs_lt k)] at z
  have hz : b.z c < 16 := (h.z_lt c).trans_le h.shape.2.2
  have inner : Slice (b.ptrs k) (8*b.z c) 8 (b.table c+8*k) :=
    Slice.map 8 (fun l : Launch.Limb => b.addr.key+b.cfg.roots l.index b.inv + 8*k)
      ⟨0,0,0,0⟩ (h.z_lt c) lt
  rw [components,show 1536+128*i+8*b.z c = 768+(768+(128*i+8*b.z c)) by omega]
  exact Slice.tail h.sources_lt (Slice.tail h.targets_lt (outer.field (by omega) inner))

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
