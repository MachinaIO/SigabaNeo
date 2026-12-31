import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Finish
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Integer

/-!
# Signed vector registers for perturbation refinement

The storage order stays polynomial-major at every precision. Only the
proof translates it to the finite coordinate order of the matrix.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)
open SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped _root_.Matrix

set_option exponentiation.threshold 1024

variable {C : Context} {r : C.Input} {w d : ℕ} {v : DigitVector w}

abbrev VectorReg (C : Context) (d w : ℕ) := Word C (d*(w*1024))

def cells (d w : ℕ) (f : Fin w → Fin 1024 → Word C d) : VectorReg C d w :=
  tabulate (w*1024) fun ij ↦ f (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2

def readCell (a : VectorReg C d w) (i : Fin w) (j : Fin 1024) : Word C d :=
  atBlock a d (finProdFinEquiv (i,j))

noncomputable def cellOrder (w : ℕ) : Fin (w*1024) ≃ Fin (flatRows (Fin w) 1024) :=
  finProdFinEquiv.symm.trans (Fintype.equivFin _)

noncomputable def vectorBits (d : ℕ) (v : DigitVector w) :=
  arrayBits (w*1024) (fun i ↦ BitVec.ofInt d (v (cellOrder w i)))

theorem cells_eq {f : Fin w → Fin 1024 → Word C d}
    (hf : ∀ i j, (f i j).bits r = BitVec.ofInt d (v (coord i j))) :
    (cells d w f).bits r = vectorBits d v := by
  apply tabulate_eq
  intro i
  exact hf _ _

theorem readCell_eq {a : VectorReg C d w} (ha : a.bits r = vectorBits d v)
    (i : Fin w) (j : Fin 1024) : (readCell a i j).bits r = BitVec.ofInt d (v (coord i j)) := by
  rw [readCell, atBlock_eq, ha, vectorBits, arrayBits_at]
  simp only [cellOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem vectorBits64 (v : DigitVector w) : vectorBits 64 v = rowBits (Equiv.refl _) v := by rfl

def inner (a : VectorReg C 80 w) (u : VectorReg C 264 w) : Word C 352 :=
  total 352 (w*1024) fun i ↦
    timesLow (signExtend (atBlock a 80 i) 352) (signExtend (atBlock u 264 i) 352) (by decide)

theorem inner_eq {a : VectorReg C 80 w} {u : VectorReg C 264 w} {x : DigitVector w}
    (ha : a.bits r = vectorBits 80 v) (hu : u.bits r = vectorBits 264 x)
    (hv : ∀ i, |v i| ≤ 2^74) (hx : ∀ i, |x i| ≤ 2^252) :
    (inner a u).bits r = BitVec.ofInt 352 (v ⬝ᵥ x) := by
  rw [dotProduct, ← Equiv.sum_comp (cellOrder w) (fun i ↦ v i * x i)]
  apply total_eq
  intro i
  rw [timesLow_eq, signExtend_eq, signExtend_eq, atBlock_eq, atBlock_eq, ha, hu,
    vectorBits, vectorBits, arrayBits_at, arrayBits_at, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h := abs_le.mp (hv (cellOrder w i))
  have h' := abs_le.mp (hx (cellOrder w i))
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega),
    BitVec.ofInt_mul]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
