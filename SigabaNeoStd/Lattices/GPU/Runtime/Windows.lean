import SigabaNeoStd.Lattices.GPU.Runtime.Digits

/-! Batch independent windowed products on the group axis of the PTX
kernel. All axes are tiled. A group owns t input digits on the left and
n + t - 1 overlapping digits on the right. -/
namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open Checked (Page)
open PtxSym.Block (low16)
open Digits (flatten flatten_at row within)
namespace Arrays

variable {g n t : ℕ} {l : List Artifact} (h : HasImages l)

def half (x : ℕ) := UInt64.ofNat (x%2^16)

theorem half_val (x : ℕ) : (low16 (half x)).toNat = x%2^16 := by
  rw [Wide.low16_toNat,half,toNat_ofNat_lt (by omega),Nat.mod_mod]

def slide (t : ℕ) (x y : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.range t, x j%2^16 * (y (i+j)%2^16)

theorem fits_slide {t : ℕ} (ht : Size t) (x y : ℕ → ℕ) (i : ℕ) :
    slide t x y i < 2^64 := calc
  _ ≤ ∑ _j ∈ Finset.range t, (2^16*2^16 : ℕ) := by
    apply Finset.sum_le_sum
    intro j _
    exact Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  _ = t * (2^16*2^16) := by simp
  _ ≤ capacity * (2^16*2^16) := Nat.mul_le_mul_right _ ht.bound
  _ < 2^64 := by decide

theorem window_val (ht : Size t) (x y : ℕ → ℕ → ℕ) (r : ℕ) {i : ℕ} (hi : i < n) :
    (Wide.Window.output (Tile.shape n t g) (half ∘ flatten t x)
      (half ∘ flatten (n+(t-1)) y) (r*n+i)).toNat = slide t (x r) (y r) i := by
  have w : (Tile.shape n t g).width = t := Nat.mul_one _
  have div : (r*n+i)/(Tile.shape n t g).rows = r := row r hi
  have base : r*(t-1)+(r*n+i) = r*(n+(t-1))+i := by rw [Nat.mul_add]; omega
  simp only [Wide.Window.output,Wide.Window.total,Wide.Window.left,Wide.Window.right,div,w,base]
  have e : (∑ j ∈ Finset.range t, (low16 ((half ∘ flatten t x) (r*t+j))).toNat *
      (low16 ((half ∘ flatten (n+(t-1)) y) (r*(n+(t-1))+i+j))).toNat) =
      slide t (x r) (y r) i := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Function.comp_apply,Function.comp_apply,flatten_at _ _ hj',Nat.add_assoc,
      flatten_at _ _ (show i+j < n+(t-1) by omega),half_val,half_val]
  rw [e]
  exact toNat_ofNat_lt (fits_slide ht _ _ _)

def grouped (g : ℕ) (hn : Size n) (ht : Size t) (x y : ℕ → ℕ → ℕ) :
    Checked l (ℕ → ℕ → ℕ) :=
  let sz : Size (max n t) := ⟨lt_of_lt_of_le hn.pos (le_max_left _ _),max_le hn.bound ht.bound⟩
  Checked.tabulate g (parallel (max n t)) sz.parallel_size.pos fun b =>
    let pos := Page.positive b sz.parallel_size.pos
    (Tile.dot (hn.packed (le_max_left n t) pos (Page.limit b)) ht
      (ht.packed (le_max_right n t) pos (Page.limit b))
      (half ∘ flatten t (fun r => x (b.start+r)))
      (half ∘ flatten (n+(t-1)) (fun r => y (b.start+r)))).submit h.dot |>.map
      fun out r i => (out (r*n+i)).toNat

theorem value_grouped (hn : Size n) (ht : Size t) (x y : ℕ → ℕ → ℕ)
    {r i : ℕ} (hr : r < g) (hi : i < n) :
    (grouped h g hn ht x y).value r i = slide t (x r) (y r) i := by
  let sz : Size (max n t) := ⟨lt_of_lt_of_le hn.pos (le_max_left _ _),max_le hn.bound ht.bound⟩
  let b := Page.locate sz.parallel_size.pos r hr
  have idx : r%parallel (max n t)*n+i < n*b.size := by
    rw [Nat.mul_comm n]
    exact within (Page.remainder sz.parallel_size.pos hr) hi
  simp only [grouped,Checked.tabulate,Checked.value_map,Checked.value_batch,dite_eq_left hr]
  rw [Launch.value _ _ idx,window_val ht _ _ _ hi]
  simp only [Page.place sz.parallel_size.pos hr]

def windows (g n t : ℕ) (x y : ℕ → ℕ → ℕ) : Checked l (ℕ → ℕ → ℕ) :=
  (Checked.batch fun r : Page n capacity =>
    Checked.batch fun j : Page t capacity =>
      grouped h g (page r) (page j)
        (fun b => offset (x b) j)
        (fun b i => y b (r.start + (i+j.start)))).map fun out b i =>
      if hi : i < n then ∑ j, out (Page.locate capacity_pos i hi) j b (i%capacity) else 0

theorem value_windows (t : ℕ) (x y : ℕ → ℕ → ℕ) {b i : ℕ} (hb : b < g) (hi : i < n) :
    (windows h g n t x y).value b i = slide t (x b) (y b) i := by
  simp only [windows,Checked.value_map,Checked.value_batch,dite_eq_left hi]
  rw [slide,← Page.sum capacity_pos]
  refine Finset.sum_congr rfl fun (j : Page t capacity) _ => ?_
  rw [value_grouped _ _ _ _ _ hb (Page.remainder capacity_pos hi),slide]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [offset]
  have p := Page.place capacity_pos hi
  rw [show (Page.locate capacity_pos i hi).start + (i%capacity+z+j.start) =
    i+(j.start+z) by omega]

end Arrays
end SigabaNeo.Lattices.GPU.Runtime
