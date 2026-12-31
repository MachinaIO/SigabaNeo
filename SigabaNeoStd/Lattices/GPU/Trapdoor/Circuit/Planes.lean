import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Registers

/-!
# Decomposing a refinement vector into eleven 24-bit planes

The highest plane carries the sign. The other ten use canonical
nonnegative representatives, also for a negative coordinate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {w k : ℕ} {u : DigitVector w}

def part24 (x : ℤ) (j : ℕ) : ℤ :=
  let d := x / 2^(24*j)
  if j = 10 then d else d % 2^24

theorem part24_bound {x : ℤ} (hx : |x| ≤ 2^252) (j : ℕ) : |part24 x j| ≤ 2^24 := by
  rw [abs_le] at hx ⊢
  unfold part24
  dsimp
  split
  · subst j
    omega
  · omega

theorem part24_sum (x : ℤ) : x = ∑ j ∈ Finset.range 11, part24 x j * 2^(24*j) := by
  have e : ∑ j ∈ Finset.range 10, part24 x j * 2^(24*j) = x % 2^(24*10) := by
    rw [← Planes.lower_sum x 24 10]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have h : i ≠ 10 := (Finset.mem_range.mp hi).ne
      simp only [part24, ite_eq_right h]
  rw [Finset.sum_range_succ, e, part24, ite_eq_left rfl, mul_comm (x / _)]
  exact (Int.emod_add_mul_ediv x _).symm

def read24 (a : Word C 264) (j : Fin 11) : U64 C :=
  let d := a.slice (24*j.val) 24
  if j.val = 10 then signExtend d 64 else d.slice 0 64

theorem read24_eq {x : ℤ} {a : Word C 264} (ha : a.bits r = BitVec.ofInt 264 x)
    (hx : |x| ≤ 2^252) (j : Fin 11) :
    (read24 a j).bits r = BitVec.ofInt 64 (part24 x j) := by
  have hl : 24*j.val + 24 ≤ 264 := by omega
  simp only [read24, part24]
  split
  · rename_i hj
    rw [signExtend_eq, Word.bits_slice, ha, slice_signed _ hl, BitVec.toInt_ofInt, hj]
    rw [abs_le] at hx
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  · rw [widen_eq, Word.bits_slice, ha, slice_signed _ hl, BitVec.toNat_ofInt,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    rfl

def plane (y : VectorReg C 264 w) (j : Fin 11) : Rows C w :=
  buildRows (.refl _) fun i k ↦ read24 (readCell y i k) j

theorem plane_eq {y : VectorReg C 264 w} (hy : y.bits r = vectorBits 264 u)
    (hu : ∀ i, |u i| ≤ 2^252) (j : Fin 11) :
    (plane y j).bits r = rowBits (.refl _) (fun i ↦ part24 (u i) j) := by
  apply buildRows_eq
  exact fun i k ↦ read24_eq (readCell_eq hy i k) (hu _) j

def initialVector (b : ℕ) (a : VectorReg C 80 w) : VectorReg C 264 w :=
  cells 264 w fun i j ↦ (signExtend (readCell a i j) 264).shiftLeft (208 - Decision.shift b)

theorem image_fits {b : ℕ} (hu : ∀ i, |u i| ≤ 2^(44+Decision.shift b)) (i) :
    |u i| ≤ 2^74 :=
  (hu i).trans (pow_le_pow_right₀ (by decide) (by have := Decision.shift_le b; omega))

theorem initialVector_eq {b : ℕ} {a : VectorReg C 80 w} (ha : a.bits r = vectorBits 80 u)
    (hu : ∀ i, |u i| ≤ 2^(44+Decision.shift b)) :
    (initialVector b a).bits r =
      vectorBits 264 (Planes.unpack (Planes.initial u (Decision.shift b))) := by
  apply cells_eq
  intro i j
  rw [Planes.unpack_initial (Decision.shift_le b) hu]
  apply shift_signed
  have h := abs_le.mp (image_fits hu (coord i j))
  rw [signExtend_eq, readCell_eq ha, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
