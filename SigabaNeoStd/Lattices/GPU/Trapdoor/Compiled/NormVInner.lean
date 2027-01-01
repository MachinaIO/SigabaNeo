import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormV
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Columns
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSquares
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Image
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Planes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Images

/-!
# Reconstructed proposal image and the circuit's initial quadratic term
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform WorkLayout

noncomputable section

variable {b w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}
    {draw work : Buffer} {heap : List Alloc} {d : Split.Data}

/-- The host selects the same grid for one or two CRT components. -/
def selected (b w : ℕ) := if Lifting.components b = 1 then kernel b w else Split.kernel b w

abbrev run (b w : ℕ) (draw work : Buffer) (heap : List Alloc) :=
  (launch w draw work heap).prog (selected b w)

def Ready (b w : ℕ) (draw work : Buffer) (heap : List Alloc) (d : Split.Data) :=
  if Lifting.components b = 1 then Input b w draw work heap d.low
  else Split.Input b w draw work heap d

/-- Both CRT residues correspond to the same component of the matrix product. -/
def Products (b : ℕ) (d : Split.Data) (t : Secret w) (p : Generated.Coordinates w) :=
  ∀ i : Fin (w*1024),
    d.low.image i.val = Lifting.first b (flatFin (rowX t)) p (Gates.cellOrder w i) ∧
    (Lifting.components b ≠ 1 →
      d.high.image i.val = Lifting.second b (flatFin (rowX t)) p (Gates.cellOrder w i))

/-- The three coefficient vectors of the squared norm before scaling. -/
def product (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (j : ℕ) : Gates.DigitVector w :=
  fun i =>
    let x := Lifting.first b (flatFin (rowX t)) p i
    let y := Lifting.second b (flatFin (rowX t)) p i
    if j = 0 then x*x else if j = 1 then 2*x*y else y*y

theorem product_bound (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b) (j i) :
    |product b t p j i| ≤ 2^100 := by
  obtain ⟨x,y,_⟩ := Lifting.ranges_generated gen hp ∅ i
  unfold product
  dsimp only
  split
  · rw [abs_mul]
    exact (mul_le_mul x x (abs_nonneg _) (by positivity)).trans (by norm_num)
  split
  · rw [abs_mul,abs_mul]
    have hx := mul_le_mul_of_nonneg_left x (abs_nonneg (2:ℤ))
    exact (mul_le_mul hx y (abs_nonneg _) (by positivity)).trans (by norm_num)
  · rw [abs_mul]
    exact (mul_le_mul y y (abs_nonneg _) (by positivity)).trans (by norm_num)

/-- Each plane is reduced independently before the signed 352-bit addition. -/
def squares (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) : DecisionFirst.Data :=
  ⟨0,fun j => tile (product b t p j)⟩

theorem small (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b) (j : ℕ) :
    |Reduction.block ((squares b t p).parts j)| < 2^127 := by
  have bound := product_bound gen hp j
  rw [squares,tile_sum gen.digits bound]
  exact (Lifting.sum_range (coordinates_le gen) (by positivity) bound Finset.univ).trans_lt
    (by norm_num)

theorem total (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b) :
    (squares b t p).total b = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2 := by
  have eq (j : ℕ) : Reduction.block ((squares b t p).parts j) = ∑ i, product b t p j i :=
    tile_sum gen.digits (product_bound gen hp j)
  simp only [DecisionFirst.Data.total,eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Lifting.value_generated gen hp i, Lifting.value]
  by_cases h : Lifting.components b = 1
  · simp [DecisionFirst.count,h,product,Lifting.second_kept h,pow_two]
  have e : Lifting.components b = 2 := by
    unfold Lifting.components at h ⊢
    split <;> rename_i hc <;> simp [hc] at h ⊢
  rw [show DecisionFirst.count b = 3 by rw [DecisionFirst.count,e]]
  simp [Finset.sum_range_succ,product]
  rw [mul_comm 2 (Decision.shift b),pow_mul]
  ring

/-- The image in circuit order and all the partial sums consumed by the leader. -/
theorem inner (h : Ready b w draw work heap d) (gen : Generated b pub t)
    (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b) (hx : Products b d t p) :
    ∃ z, Result (run b w draw work heap) z ∧
      (∀ i : Fin (w*1024), available draw z.mem (imageIndex w+i.val)
        (((flatFin (rowX t))ᵀ *ᵥ p) (Gates.cellOrder w i))) ∧
      ∀ j < DecisionFirst.count b, Column b work z.mem j (product b t p j) := by
  unfold run selected Ready at *
  by_cases hc : Lifting.components b = 1
  · rw [ite_eq_left hc] at h ⊢
    obtain ⟨z,go⟩ := execute h
    refine ⟨z,go.finished,?_,?_⟩
    · intro i
      rw [← Lifting.first_kept (Lifting.column_generated gen) (Lifting.proposal_bound hp) hc,
        ← (hx i).1]
      exact values go i.isLt
    intro j hj k hk
    rw [DecisionFirst.count,hc] at hj
    obtain rfl : j = 0 := by omega
    let c : Group w := ⟨k,by omega⟩
    have out := reports (start := pitch b w) (P := machine b w draw work heap) (n := (4*w)*1*1)
      (W := save w draw) (partials h) go c
    have hg : chunks (d.low.terms w) c.val = tile (product b t p 0) k := by
      apply tile_matches (product_bound gen hp 0) _ hk
      intro j i eq _
      simp only [Data.terms,show c.val%(4*w) = k from Nat.mod_eq_of_lt hk,← eq,(hx i).1,
        product,↓reduceIte]
    rw [hg] at out
    simpa only [Nat.mul_zero,Nat.zero_add] using out
  · rw [ite_eq_right hc] at h ⊢
    obtain ⟨z,go⟩ := Split.execute h
    refine ⟨z,go.finished,?_,?_⟩
    · intro i
      rw [← Lifting.value_generated gen hp (Gates.cellOrder w i),Lifting.value,← (hx i).1,← (hx i).2 hc]
      exact Split.values go i.isLt
    intro j hj k hk
    have le : j < 3 := by rcases DecisionFirst.count_cases b with a|a <;> omega
    let c : Group w := ⟨k,by omega⟩
    have out := Split.parts h go le c
    have hg : Reduction.block (d.terms w j c.val) = tile (product b t p j) k := by
      apply tile_matches (product_bound gen hp j) _ hk
      intro r i eq _
      simp only [Split.Data.terms,Split.atBlock,show c.val%(4*w) = k from Nat.mod_eq_of_lt hk,
        ← eq,(hx i).1,(hx i).2 hc,product]
    rw [hg] at out
    exact out

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
