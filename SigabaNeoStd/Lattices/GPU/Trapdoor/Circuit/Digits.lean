import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Expanded
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Collect

/-!
# Columns and coefficient-major input words

The public split at the minimum digit count covers every profile,
including a single digit and redundant high digits. The accepted
columns are transposed into polynomial-major order exactly once.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Lattices.RingMatrix (flatVec)

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Lanes Profile
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

variable {C : Context} {r : C.Input} {N b n w k : ℕ} {u : Cursor}

theorem column_eq (pr : Radix 2013265921 b n (Profile.G b) 0) (k : ℕ)
    {x : ZMod 2013265921} {v : U64 C} {a : Word C (65*N)} (hv : Holds r v x)
    (ha : OnTape (a.bits r) u) :
    Stores r (expanded b n N k (n+1) v a) id (u.run (columnScript pr k x)) := by
  apply expanded_eq pr k (n+1) hv ha
  intro y c
  rfl

def digitColumn (b w : ℕ) (v : U64 C) (a : Feed C (columnWords b w)) : Result C w :=
  let n := Nat.clog b 2013265921 - 1
  let k := w - Nat.clog b 2013265921
  if h : n+1+k = w then
    h ▸ expanded b n (columnWords b w) k (n+1) v (buffer a)
  else halt w false

private def resize {m : ℕ} (p : Plan (ZV n) n) (e : n = w) (s : Script (1/2^18) m p) :
    Script (1/2^18) m (e ▸ p : Plan (ZV w) w) := by subst n; exact s

theorem castColumn_eq {m : ℕ} {p : Plan (ZV n) n}
    (s : Script (1/2^18) m p) {a : Result C n} {v : Words64 N}
    (ha : Stores r a id (s.read N v)) (e : n = w) :
    Stores r (e ▸ a : Result C w) id ((resize p e s).read N v) := by
  subst n
  exact ha

theorem digitColumn_eq (pr : Profile 2013265921 b w (Profile.G b) 0)
    {x : ZMod 2013265921} {v : U64 C} {a : Feed C (columnWords b w)}
    {t : Words64 (columnWords b w)} (hv : Holds r v x) (ha : Reads r a t) :
    Stores r (digitColumn b w v a) id ((gadgetScript pr x).read (columnWords b w) t) := by
  have hs := column_eq pr.prefixRadix (w - Nat.clog b 2013265921) hv (buffer_eq ha)
  rw [Cursor.init] at hs
  simp only [digitColumn, pr.count, ↓reduceDIte]
  exact castColumn_eq _ hs pr.count

def transposed (w : ℕ) (i : Fin (w*1024)) : Fin 1024 × Fin w :=
  (finProdFinEquiv.symm i).swap

def digitArray (b w : ℕ) (v : Tile C) (a : Feed C (Layout.onlineWords b w)) :
    Result C (w*1024) :=
  assemble (transposed w) fun i ↦ digitColumn b w (readDword v i)
    (fun j ↦ a (finProdFinEquiv (j,i)))

noncomputable def rowIndex : Fin 1024 ≃ Fin (flatRows Unit 1024) :=
  (Equiv.punitProd (Fin 1024)).symm.trans (Fintype.equivFin _)

theorem rowIndex_coeff (f : Target) (i : Fin 1024) :
    coeffOrder (fun _ : Unit ↦ f) (rowIndex i) = f.coeffs i := by
  change flatVec (fun _ : Unit ↦ f) ((Fintype.equivFin _).symm (Fintype.equivFin _ ((),i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem coeffOrder_sub (u v : Target) :
    coeffOrder (fun _ : Unit ↦ u - v) =
      coeffOrder (fun _ : Unit ↦ u) - coeffOrder (fun _ : Unit ↦ v) := by
  funext i
  simp only [coeffOrder, Function.comp_apply, flatVec, Negacyclic.coeffs_sub, Pi.sub_apply]

theorem digitIndex_eq (w : ℕ) (i : Fin (w*1024)) :
    (digitOrder 1024 (Equiv.punitProd (Fin w))).symm
      (coord (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      (rowIndex (transposed w i).1, (transposed w i).2) := by
  simp only [digitOrder, Equiv.coe_fn_symm_mk, coord, Equiv.symm_apply_apply]
  rfl

theorem digitArray_eq {pub : Public w} {t : Secret w} (h : Generated b pub t)
    {v : Tile C} {f : Target} {a : Feed C (Layout.onlineWords b w)}
    {l : Words64 (Layout.onlineWords b w)}
    (hv : v.bits r = coefficients f) (ha : Reads r a l) :
    Represents r (digitArray b w v a) (rowBits (Equiv.refl (Fin w)))
      (Run.digits h (coeffOrder (fun _ : Unit ↦ f)) (Layout.online b w l)) := by
  rw [Run.digits_eq, Run.sequentialDigits, Run.array, digitArray]
  apply assemble_eq _ _ rowIndex
  · intro i
    rw [rowIndex_coeff]
    apply digitColumn_eq _ (coefficient_at mainTable hv i)
    intro j
    change _ = (Layout.online b w l (Fintype.equivFin _ ((),i)) j).val
    rw [Layout.online_at]
    exact ha _
  · intro y
    simp only [rowBits, Equiv.refl_symm, Equiv.refl_apply, blocks_apply, digitIndex_eq]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
