import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Digits

/-!
# The per-coefficient columns form the online digit array

The status word of the launch is zero exactly when the sequential
digit sampler accepts the same tape. Every accepted column is then a
row of the polynomial-major digit array.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Profile

variable {pub : Public 31} {t : Secret 31}

/-- A canonical coefficient of an accepted proposal reads its column
with the script of the sequential sampler. -/
theorem column_eq (a : Values) (f : Compiled.Tape) (gen : Generated 2 pub t) (v : Target)
    (h : ∀ i : Fin 1024, a.target i.val < Entry.modulus) (ok : a.status = 0)
    (eq : ∀ i : Fin 1024, a.diff i.val = v.coeffs i) (i : Fin 1024) :
    a.column f i.val =
      Lanes.read (gadgetScript (widths gen.base gen.cover)
        (coeffOrder (fun _ : Unit => v) (Gates.rowIndex i))) (columnWords 2 31)
        (Column.online f (Gates.rowIndex i)) := by
  rw [Gates.rowIndex_coeff,Values.column,ite_eq_left ⟨h i,ok⟩,eq i]
  exact (Column.read (widths gen.base gen.cover) (v.coeffs i) f i).symm

/-- Digit `j` of coefficient `i` in the polynomial-major array. -/
theorem index (j : Fin 31) (i : Fin 1024) :
    (digitOrder 1024 (Equiv.punitProd (Fin 31))).symm (Gates.coord j i) =
      (Gates.rowIndex i,j) := by
  simpa only [Gates.transposed,Equiv.symm_apply_apply,Prod.swap] using
    Gates.digitIndex_eq 31 (finProdFinEquiv (j,i))

theorem rejected (a : Values) (f : Compiled.Tape) (gen : Generated 2 pub t) (v : Target)
    (h : ∀ i : Fin 1024, a.target i.val < Entry.modulus) (ok : a.status = 0)
    (eq : ∀ i : Fin 1024, a.diff i.val = v.coeffs i)
    (out : Run.digits gen (coeffOrder (fun _ : Unit => v)) (Column.online f) = none) :
    a.cap f ≠ 0 := by
  intro zero
  have all := (a.cap_zero f).mp zero
  rw [Run.digits,Run.array,Option.map_eq_none_iff,collect] at out
  split at out
  · cases out
  · rename_i bad
    apply bad
    intro r
    have hr := all (Gates.rowIndex.symm r)
    rw [column_eq a f gen v h ok eq,Equiv.apply_symm_apply] at hr
    exact hr

theorem accepted (a : Values) (f : Compiled.Tape) (gen : Generated 2 pub t) (v : Target)
    (h : ∀ i : Fin 1024, a.target i.val < Entry.modulus) (ok : a.status = 0)
    (eq : ∀ i : Fin 1024, a.diff i.val = v.coeffs i) {z : ZV (flatRows (Fin 31) 1024)}
    (out : Run.digits gen (coeffOrder (fun _ : Unit => v)) (Column.online f) = some z) :
    a.cap f = 0 ∧
      ∀ i : Fin 1024, a.column f i.val = some (fun j : Fin 31 => z (Gates.coord j i)) := by
  rw [Run.digits,Run.array,Option.map_eq_some_iff] at out
  obtain ⟨c,hc,rfl⟩ := out
  rw [collect] at hc
  split at hc
  swap
  · cases hc
  rename_i good
  have rows := Option.some.inj hc
  have value : ∀ i : Fin 1024, a.column f i.val = some (fun j : Fin 31 =>
      blocks (digitOrder 1024 (Equiv.punitProd (Fin 31))) c (Gates.coord j i)) := by
    intro i
    rw [column_eq a f gen v h ok eq]
    refine (Option.some_get (good (Gates.rowIndex i))).symm.trans (congrArg some ?_)
    refine (congrFun rows (Gates.rowIndex i)).trans (funext fun j => ?_)
    rw [blocks_apply,index j i]
  refine ⟨(a.cap_zero f).mpr fun i => ?_,value⟩
  rw [value i]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
