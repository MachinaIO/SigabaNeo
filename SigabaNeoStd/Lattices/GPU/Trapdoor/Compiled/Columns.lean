import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partials
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Registers

/-!
# Interpreting the `4*w` physical tiles of a column in circuit order
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout
open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

noncomputable section

variable {base w : ℕ} {x : Gates.DigitVector w}

def tile (x : Gates.DigitVector w) := Reduction.pairSum (x ∘ Gates.cellOrder w)

theorem tile_matches (hx : ∀ i, |x i| ≤ 2^100)
    (v : ℕ → ℤ) {k : ℕ} (hk : k < (4*w))
    (agree : ∀ j, ∀ i : Fin (w*1024), i.val = k*256+j → j < 256 →
      v j = x (Gates.cellOrder w i)) :
    Reduction.block v = tile x k := by
  have ha (j) (hj : j < 256) : v j = Reduction.get (x ∘ Gates.cellOrder w) (k*256+j) := by
    have h : k*256+j < w*1024 := by omega
    rw [Reduction.get,dite_eq_left h]
    exact agree _ _ rfl hj
  have hb (i : Fin (w*1024)) : |(x ∘ Gates.cellOrder w) i| ≤ 2^100 := hx _
  rw [tile,Reduction.partial_eq hb,
    Reduction.block_eq (B := 2^100) (by norm_num) (by norm_num)
      (fun j hj => (ha j hj).symm ▸ Reduction.get_lt hb _)]
  exact Finset.sum_congr rfl fun j hj => ha j (Finset.mem_range.mp hj)

theorem tile_zero (x : Gates.DigitVector w) {k : ℕ} (hk : (4*w) ≤ k) :
    tile x k = 0 := by
  rw [tile,Reduction.pairSum,ite_eq_right]
  unfold Reduction.tileCount
  omega

theorem tile_sum (hw : w ≤ 60) (hx : ∀ i, |x i| ≤ 2^100) :
    Reduction.block (tile x) = ∑ i, x i :=
  Reduction.sum_order (Gates.cellOrder w) x (by omega) hx

def Column (base : ℕ) (work : Buffer) (M : Mem) (j : ℕ) (x : Gates.DigitVector w) :=
  ∀ k < (4*w), available work M (pitch base w+((4*w)*j+k)) (tile x k)

theorem Column.reduce (hw : w ≤ 60) {work : Buffer} {M : Mem} {j : ℕ} (h : Column base work M j x)
    (hx : ∀ i, |x i| ≤ 2^100) :
    ∃ a : ℕ → ℤ, (∀ k < (4*w), available work M (pitch base w+((4*w)*j+k)) (a k)) ∧
      (∀ k, (4*w) ≤ k → a k = 0) ∧ (∀ k, |a k| ≤ 2^108) ∧ Reduction.block a = ∑ i, x i :=
  ⟨tile x,h,fun _ => tile_zero x,fun _ => Reduction.partial_bound (fun _ => hx _) _,tile_sum hw hx⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
