import SigabaNeoStd.Lattices.GPU.Runtime.Tile

/-! Array operations whose lengths need not fit in a machine word.
The final page requires no padding. -/
namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open Checked (Page)

namespace Arrays

variable {n : ℕ} {l : List Artifact} (h : HasImages l)

/-- Index a port in constant time, preserving the total list convention. -/
def indexed {α : Type} (xs : List α) (fallback : α) : View α :=
  let data := xs.toArray
  ⟨fun i => data[i]?.getD fallback⟩

theorem indexed_eq {α : Type} (xs : List α) (fallback : α) :
    (indexed xs fallback).get = fun i => xs.getD i fallback := by
  funext i
  simp only [indexed,List.getElem?_toArray,List.getD_eq_getElem?_getD]

def offset {α : Type} (x : ℕ → α) (j : Page n capacity) (i : ℕ) := x (j.start + i)

theorem page {n : ℕ} (j : Page n capacity) : Size j.size := Size.page j ⟨capacity_pos,le_rfl⟩

def select (n : ℕ) (b : ℕ → Bool) (x y : ℕ → UInt64) : Checked l (ℕ → UInt64) :=
  Checked.tabulate n capacity capacity_pos fun j =>
    (Tile.select (page j) ⟨offset b j, fun t => offset (if t then x else y) j⟩).submit h.select

theorem value_select (b : ℕ → Bool) (x y : ℕ → UInt64) {i : ℕ} (hi : i < n) :
    (select h n b x y).value i = if b i then x i else y i := by
  apply Checked.value_tabulate (v := fun i => if b i then x i else y i) _ hi
  intro j k hk
  rw [Launch.value _ _ hk]
  change (if b (j.start+k/1) then x else y) (j.start+k) = _
  rw [Nat.div_one]; split <;> rfl

def pop (n : ℕ) (x : ℕ → UInt64) : Checked l (ℕ → ℕ) :=
  Checked.tabulate n capacity capacity_pos fun j =>
    ((Tile.pop (page j) (offset x j)).submit h.pop).map fun out i => (out i).toNat

theorem value_pop (x : ℕ → UInt64) {i : ℕ} (hi : i < n) :
    (pop h n x).value i = Wide.ones (x i) := by
  apply Checked.value_tabulate (v := fun i => Wide.ones (x i)) _ hi
  intro j k hk
  simp only [Checked.value_map,Launch.value _ _ hk,Wide.pop,offset]
  apply toNat_ofNat_lt
  exact lt_of_le_of_lt (List.length_filter_le _ _) (by rw [List.length_range]; decide)

def limb (x : ℕ) := UInt64.ofNat (x%2^32)

def add (n : ℕ) (x y : ℕ → ℕ) : Checked l (ℕ → ℕ) :=
  Checked.tabulate n capacity capacity_pos fun j =>
    ((Tile.add (page j) (limb ∘ offset x j) (limb ∘ offset y j)).submit h.add).map
      fun out i => (out i).toNat

theorem limb_val (x : ℕ) : (low32 (limb x)).toNat = x%2^32 := by
  rw [low32_toNat,limb,toNat_ofNat_lt (by omega),Nat.mod_mod]

theorem value_add (x y : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    (add h n x y).value i = x i%2^32 + y i%2^32 := by
  apply Checked.value_tabulate (v := fun i => x i%2^32 + y i%2^32) _ hi
  intro j k hk
  simp only [Checked.value_map,Launch.value _ _ hk,Wide.sum,Function.comp_apply,offset,
    UInt64.toNat_add,limb_val]
  omega

end Arrays
end SigabaNeo.Lattices.GPU.Runtime
