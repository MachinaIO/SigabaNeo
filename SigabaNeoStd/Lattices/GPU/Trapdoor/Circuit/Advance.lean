import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Image
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Planes

/-!
# One step of precision refinement

Each row of the temporary buffer is the signed result of a separate
Gram product. Only the low 300 bits of the sum affect the shifted
264-bit result. Negative coordinates use floor division.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

set_option exponentiation.threshold 1024

variable {u : DigitVector w} {g ga : Cache C w}

def products (g ga : Cache C w) (y : VectorReg C 264 w) :=
  tabulate 11 fun j ↦ gramProduct g ga (plane y j)

def addPlanes (a : Fin 11 → U64 C) : Word C 264 :=
  (total 300 11 fun j ↦ (signExtend (a j) 300).shiftLeft (24*j.val)).slice 36 264

theorem addPlanes_eq {a : Fin 11 → U64 C} {x : ℕ → ℤ}
    (ha : ∀ j, (a j).bits r = BitVec.ofInt 64 (x j))
    (hx : ∀ j : Fin 11, |x j| ≤ 2^59) :
    (addPlanes a).bits r = BitVec.ofInt 264 (Planes.planeSum x / 2^36) := by
  have he := total_eq (x := fun i : Fin 11 ↦ x i * 2^(24*i.val))
    (fun i ↦ shift_signed (signExtend64 (ha i) ((hx i).trans_lt (by decide)) 300) (24*i.val))
  rw [addPlanes, Word.bits_slice, he, slice_signed _ (by decide)]
  rw [Planes.planeSum, ← Fin.sum_univ_eq_sum_range]

def advanceVector (g ga : Cache C w) (y : VectorReg C 264 w) : VectorReg C 264 w :=
  (products g ga y).share (.constant 0 0) fun a _ ↦
    cells 264 w fun i j ↦ addPlanes fun k ↦
      atRow (.refl _) (atBlock a (64*(w*1024)) k) i j

set_option maxRecDepth 3500 in
theorem advanceVector_eq (h : Generated b pub t)
    (hg : g.bits r = tiles mainTable finProdFinEquiv (gramLimb 2013265921 t))
    (hd : ga.bits r = tiles auxTable finProdFinEquiv (gramLimb 1811939329 t))
    {y : VectorReg C 264 w} (hy : y.bits r = vectorBits 264 u) (hu : ∀ i, |u i| ≤ 2^252) :
    (advanceVector g ga y).bits r = vectorBits 264
      (fun i ↦ (((flatFin (rowX t))ᵀ * flatFin (rowX t)) *ᵥ u) i / 2^36) := by
  let X := flatFin (rowX t)
  let K : Integral (flatRows (Fin w) 1024) (flatRows (Fin w) 1024) := Xᵀ * X
  let f := fun j : ℕ ↦ fun i ↦ part24 (u i) j
  have hf (j : ℕ) (i) : |f j i| ≤ 2^24 := part24_bound (hu i) j
  have he : (products g ga y).bits r = arrayBits 11
      (fun j ↦ rowBits (.refl _) (K *ᵥ f j)) :=
    tabulate_eq fun j ↦ gramProduct_eq h hg hd (plane_eq hy hu j) (hf j)
  unfold advanceVector
  apply Word.share_eq
  intro D s a _ ha _
  apply cells_eq
  intro i j
  rw [← Planes.planeSum_mulVec K f u (fun l ↦ part24_sum (u l))]
  apply addPlanes_eq
  · intro k
    have hm : (atBlock a (64*(w*1024)) k).bits s = rowBits (.refl _) (K *ᵥ f k) := by
      rw [atBlock_eq, ha, he, arrayBits_at]
    exact atRow_eq _ hm i j
  · intro k
    exact (Planes.gram_bound (rowBound_le h) (by decide) (hf k) _).trans (by decide)

theorem nextVector_eq (h : Generated b pub t)
    (hg : g.bits r = tiles mainTable finProdFinEquiv (gramLimb 2013265921 t))
    (hd : ga.bits r = tiles auxTable finProdFinEquiv (gramLimb 1811939329 t))
    {y : VectorReg C 264 w} {k : ℕ}
    (hy : y.bits r = vectorBits 264
      (Planes.unpack (Planes.state (flatFin (rowX t)) (Decision.shift b) u k)))
    (hu : ∀ i, |u i| ≤ 2^(44+Decision.shift b)) :
    (advanceVector g ga y).bits r = vectorBits 264
      (Planes.unpack (Planes.state (flatFin (rowX t)) (Decision.shift b) u (k+1))) := by
  have hf := Planes.fits_state (rowBound_le h) (Decision.shift_le b) hu k
  rw [advanceVector_eq h hg hd hy hf.value, Planes.state_succ]
  exact congrArg (vectorBits 264) (funext fun i ↦ (Planes.unpack_advance (rowBound_le h) hf i).symm)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
