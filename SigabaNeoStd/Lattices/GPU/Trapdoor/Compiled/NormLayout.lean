import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SumWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Plane
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormTree
import SigabaNeoStd.GPU.PTX.Block.Preserve
import SigabaNeoStd.GPU.PTX.Block.PairRead

/-! # Runtime rows, coefficient addresses and lane ownership -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

abbrev size (s : Shape) := s.width*1*1
abbrev Lanes (s : Shape) := CTA (size s)

def descriptor (s : Shape) (key : ℕ) : Launch KeyOp :=
  Launch.grid1 .norm s.width [s.packed,key]

abbrev call (s : Shape) (key : ℕ) (heap : List Alloc) := (descriptor s key).native heap

abbrev prog (s : Shape) (key : ℕ) (heap : List Alloc) : Machine (Lanes s) :=
  (call s key heap).prog norm_kernel

theorem ordinary : Ordinary norm_kernel := ⟨fun _ => rfl,rfl,rfl⟩

def span (s : Shape) := s.cells*s.width
def step (k j : ℕ) := k+j*256
def visits (s : Shape) (k : ℕ) := (s.cells+255-k)/256
def pos (s : Shape) (c k j : ℕ) := s.cells*c + step k j

structure Key (s : Shape) (key : ℕ) (heap : List Alloc) : Prop where
  gram : ∀ i < 2, Region heap 6 (s.gram i) 4 (span s) (key+s.gram i)
  bound : Region heap 6 s.bound 8 1 (key+s.bound)
  status : Region heap 6 s.keyStatus 4 1 (key+s.keyStatus)

variable {s : Shape} {key c i j k : ℕ} {heap : List Alloc}

theorem gram_eq (s : Shape) (i : ℕ) : s.gram i = s.gram 0+4*span s*i := by
  unfold Shape.gram span; ring

theorem bound_eq (s : Shape) : s.bound = s.gram 0+8*span s := by
  unfold Shape.bound Shape.gram span Shape.dim; ring

theorem Key.lt (h : Key s key heap) (placed : Placed heap) : key < 2^64 := by
  have := h.status.end_le placed
  omega

theorem row_lt (c : Fin (size s)) : c.val < s.width := by simpa [size] using c.isLt

theorem active (_hk : k < 256) : j < visits s k ↔ step k j < s.cells := by
  unfold step visits
  omega

theorem inside (c : Fin (size s)) (h : step k j < s.cells) :
    pos s c k j < span s := Coordinates.bound h (row_lt c)

theorem unique {t u : Lanes s} (hj : j < visits s t.2) (hi : i < visits s u.2)
    (e : pos s t.1 t.2 j = pos s u.1 u.2 i) : t = u ∧ j = i := by
  obtain ⟨r,st⟩ := Coordinates.split_eq ((active t.2.isLt).mp hj)
    ((active u.2.isLt).mp hi) e
  unfold step at st
  exact ⟨Prod.ext (Fin.ext r) (Fin.ext (by omega)),by omega⟩

theorem cover (h : s.Valid) (hi : i < span s) :
    ∃ t : Lanes s, ∃ j < visits s t.2, i = pos s t.1 t.2 j := by
  have pos' := h.cells_range.1
  let m := i%s.cells
  have hm : m < s.cells := Nat.mod_lt _ pos'
  have hc : i/s.cells < size s := by
    simp only [size,Nat.mul_one]
    rw [Nat.div_lt_iff_lt_mul pos',Nat.mul_comm]
    exact hi
  have ht : m%256 < 256 := Nat.mod_lt _ (by decide)
  have e : step (m%256) (m/256) = m := by unfold step; omega
  refine ⟨(⟨i/s.cells,hc⟩,⟨m%256,ht⟩),m/256,(active ht).mpr (by rw [e]; exact hm),?_⟩
  change i = s.cells*(i/s.cells)+step (m%256) (m/256)
  rw [e,Nat.add_comm]
  exact (Nat.mod_add_div i s.cells).symm

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
