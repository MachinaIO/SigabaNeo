import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Digits

/-!
# The per-coefficient columns form the online digit array

The status word of the launch is zero exactly when the sequential
digit sampler accepts the same tape. Every accepted column is then a
row of the polynomial-major digit array.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Profile

variable {b w : ℕ} {pub : Public w} {t : Secret w}

/-- A canonical coefficient of an accepted proposal reads its column
with the script of the sequential sampler. -/
theorem column_eq (a : Values) (f : Compiled.Tape) (gen : Generated b pub t) (v : Target)
    (h : ∀ i : Fin 1024, a.target i.val < Entry.modulus) (ok : a.status = 0)
    (eq : ∀ i : Fin 1024, a.diff i.val = v.coeffs i) (i : Fin 1024) :
    a.column (widths gen.base gen.cover) f i.val =
      Lanes.read (gadgetScript (widths gen.base gen.cover)
        (coeffOrder (fun _ : Unit => v) (Gates.rowIndex i))) (columnWords b w)
        (RadixTrace.online b w f (Gates.rowIndex i)) := by
  rw [Gates.rowIndex_coeff,Values.column,ite_eq_left ⟨h i,ok⟩,eq i]
  exact (RadixTrace.read (widths gen.base gen.cover) (v.coeffs i) f i).symm

/-- Digit `j` of coefficient `i` in the polynomial-major array. -/
theorem index (j : Fin w) (i : Fin 1024) :
    (digitOrder 1024 (Equiv.punitProd (Fin w))).symm (Gates.coord j i) =
      (Gates.rowIndex i,j) := by
  simpa only [Gates.transposed,Equiv.symm_apply_apply,Prod.swap] using
    Gates.digitIndex_eq w (finProdFinEquiv (j,i))

theorem rejected (a : Values) (f : Compiled.Tape) (gen : Generated b pub t) (v : Target)
    (h : ∀ i : Fin 1024, a.target i.val < Entry.modulus) (ok : a.status = 0)
    (eq : ∀ i : Fin 1024, a.diff i.val = v.coeffs i)
    (out : Run.digits gen (coeffOrder (fun _ : Unit => v)) (RadixTrace.online b w f) = none) :
    a.cap (widths gen.base gen.cover) f ≠ 0 := by
  intro zero
  have all := (a.cap_zero (widths gen.base gen.cover) f).mp zero
  rw [Run.digits,Run.array,Option.map_eq_none_iff,collect] at out
  split at out
  · cases out
  · rename_i bad
    apply bad
    intro r
    have hr := all (Gates.rowIndex.symm r)
    rw [column_eq a f gen v h ok eq,Equiv.apply_symm_apply] at hr
    exact hr

theorem accepted (a : Values) (f : Compiled.Tape) (gen : Generated b pub t) (v : Target)
    (h : ∀ i : Fin 1024, a.target i.val < Entry.modulus) (ok : a.status = 0)
    (eq : ∀ i : Fin 1024, a.diff i.val = v.coeffs i) {z : ZV (flatRows (Fin w) 1024)}
    (out : Run.digits gen (coeffOrder (fun _ : Unit => v)) (RadixTrace.online b w f) = some z) :
    a.cap (widths gen.base gen.cover) f = 0 ∧
      ∀ i : Fin 1024, a.column (widths gen.base gen.cover) f i.val = some (fun j : Fin w => z (Gates.coord j i)) := by
  rw [Run.digits,Run.array,Option.map_eq_some_iff] at out
  obtain ⟨c,hc,rfl⟩ := out
  rw [collect] at hc
  split at hc
  swap
  · cases hc
  rename_i good
  have rows := Option.some.inj hc
  have value : ∀ i : Fin 1024, a.column (widths gen.base gen.cover) f i.val = some (fun j : Fin w =>
      blocks (digitOrder 1024 (Equiv.punitProd (Fin w))) c (Gates.coord j i)) := by
    intro i
    rw [column_eq a f gen v h ok eq]
    refine (Option.some_get (good (Gates.rowIndex i))).symm.trans (congrArg some ?_)
    refine (congrFun rows (Gates.rowIndex i)).trans (funext fun j => ?_)
    rw [blocks_apply,index j i]
  refine ⟨(a.cap_zero (widths gen.base gen.cover) f).mpr fun i => ?_,value⟩
  rw [value i]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
