import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Refine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# Forward transforms of the eleven digit planes

The digit kernels store plane `l` of coefficient `k` of polynomial `j` at
word `(j*11+l)*1024+k` of each of the two residue arrays. The forward grid
therefore sees `w*11` contiguous polynomials per prime, and row `j*11+l`
of its output is the transform that `Transform.planeLimb` multiplies by the
cached Gram matrix.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Plane
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

open WorkLayout

variable {base w p : ℕ}

/-! ## Indexing -/

/-- The flat index of coefficient `k` of polynomial `j`. -/
def cell (j : Fin w) (k : Fin 1024) : Fin (w*1024) :=
  ⟨j.val*1024+k.val,by have := j.isLt; have := k.isLt; nlinarith⟩

/-- The row of the transform grid that holds plane `l` of polynomial `j`. -/
def row (j : Fin w) (l : Fin 11) : Fin (w*11) :=
  ⟨j.val*11+l.val,by have := j.isLt; have := l.isLt; nlinarith⟩

/-- The polynomial of a row of the transform grid. -/
def poly (m : Fin (w*11)) : Fin w :=
  ⟨m.val/11,Nat.div_lt_of_lt_mul (by have := m.isLt; omega)⟩

/-- The plane of a row of the transform grid. -/
def digit (m : Fin (w*11)) : Fin 11 := ⟨m.val%11,Nat.mod_lt _ (by decide)⟩

theorem poly_row (j : Fin w) (l : Fin 11) : poly (row j l) = j :=
  Fin.ext (by have := l.isLt; simp only [poly,row]; omega)

theorem digit_row (j : Fin w) (l : Fin 11) : digit (row j l) = l :=
  Fin.ext (by have := l.isLt; simp only [digit,row]; omega)

theorem row_poly (m : Fin (w*11)) : row (poly m) (digit m) = m :=
  Fin.ext (by simp only [poly,digit,row]; omega)

/-- The address computed by the digit kernels is the word of a row of the grid. -/
theorem address_cell (j : Fin w) (k : Fin 1024) (l : ℕ) :
    Digits.address (cell j k).val l = (j.val*11+l)*1024+k.val := by
  have := k.isLt
  simp only [Digits.address,cell]
  omega

theorem address_row (m : Fin (w*11)) (k : Fin 1024) :
    Digits.address (cell (poly m) k).val (digit m).val = m.val*1024+k.val := by
  rw [address_cell]
  simp only [poly,digit]
  omega

theorem word_lt (m : Fin (w*11)) (k : Fin 1024) : m.val*1024+k.val < w*11*1024 := by
  have := m.isLt
  have := k.isLt
  omega

/-- The register order of a cell is the coefficient order of the polynomials. -/
theorem cellOrder_cell (j : Fin w) (k : Fin 1024) :
    Gates.cellOrder w (cell j k) = Fintype.equivFin (Fin w × Fin 1024) (j,k) := by
  have e : finProdFinEquiv.symm (cell j k) = (j,k) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp only [cell,finProdFinEquiv_apply_val]
    omega
  simp only [Gates.cellOrder,Equiv.trans_apply,e]

/-! ## Stored words -/

/-- A stored residue is the canonical representative of the coefficient that
`readMod` gives to the transform. -/
theorem read_val [NeZero p] (hl : 2^24 < p) (hu : p < 2^31) {a : ℕ → Gates.DigitVector w}
    (fit : Planes.Fits a) (l : ℕ) (j : Fin w) (k : Fin 1024) :
    ((readMod (ι := Fin w) (N := 1024) p (Planes.residues a l p) j).coeffs k).val =
      residue (a l (Gates.cellOrder w (cell j k))) p := by
  rw [cellOrder_cell]
  change (((residue (a l (Fintype.equivFin (Fin w × Fin 1024) (j,k))) p : ℕ) : ℤ) : ZMod p).val = _
  have b := abs_le.mp (fit.plane l (Fintype.equivFin (Fin w × Fin 1024) (j,k)))
  have e := residue_eq hu (x := a l (Fintype.equivFin (Fin w × Fin 1024) (j,k)))
    (by omega) (by omega)
  have lt := Int.emod_lt_of_pos (a l (Fintype.equivFin (Fin w × Fin 1024) (j,k)))
    (by omega : (0:ℤ) < p)
  rw [Int.cast_natCast,ZMod.val_natCast_of_lt (by omega)]

/-- The polynomial in a row of the grid. -/
def source (p : ℕ) (a : ℕ → Gates.DigitVector w) (m : Fin (w*11)) :
    Negacyclic (ZMod p) 1024 :=
  readMod (ι := Fin w) (N := 1024) p (Planes.residues a (digit m).val p) (poly m)

theorem source_row (a : ℕ → Gates.DigitVector w) (j : Fin w) (l : Fin 11) :
    source p a (row j l) =
      readMod (ι := Fin w) (N := 1024) p (Planes.residues a l.val p) j := by
  rw [source,poly_row,digit_row]

variable {work : Buffer} {M : Mem} {a : ℕ → Gates.DigitVector w}
  {bits : BitVec (264*(w*1024))}

/-- The main residue array, read as the rows of the grid. -/
theorem main_words (ha : Digits.Represents base work M a bits) (m : Fin (w*11)) (k : Fin 1024) :
    work.initialized M 4 (m.val*1024+k.val) ((source 2013265921 a m).coeffs k).val := by
  have h := (ha.arrays (cell (poly m) k) (digit m).val (digit m).isLt).1
  rw [address_row] at h
  rw [source,read_val (by decide) (by decide) ha.fits]
  exact h

/-- The auxiliary residue array, read as the rows of the grid. Its first
word follows the workspace pitch, including any padding. -/
theorem aux_words (ha : Digits.Represents base work M a bits) (m : Fin (w*11)) (k : Fin 1024) :
    work.initialized M 4 (pitch base w+(m.val*1024+k.val))
      ((source 1811939329 a m).coeffs k).val := by
  have h := (ha.arrays (cell (poly m) k) (digit m).val (digit m).isLt).2
  rw [address_row,Nat.add_comm] at h
  rw [source,read_val (by decide) (by decide) ha.fits]
  exact h

/-! ## The launch -/

/-- The forward grid over the buffer of the digit kernels writes, in row
`j*11+l` of both destination arrays, the transform of plane `l` of polynomial
`j`: the operand of `Transform.planeLimb` for the main and the auxiliary prime. -/
theorem forward (ha : Digits.Represents base work M a bits) {b : Ntt.Pair (w*11)}
    (r : b.Ready true)
    (main : work.Feeds M b.lo.src (b.start true) 4 (w*11*1024) 0 0)
    (aux : work.Feeds M b.hi.src (b.start true) 4 (w*11*1024) (pitch base w) 0) :
    ∃ s, Result (Ntt.machine (w*11) 2 b.packed b.heap true) s ∧
      ∀ (j : Fin w) (l : Fin 11) (k : Fin 1024),
        b.lo.dst.initialized s.mem 4 ((j.val*11+l.val)*1024+k.val)
          (mainTable.transform (readMod (ι := Fin w) (N := 1024) 2013265921
            (Planes.residues a l.val 2013265921) j) k).val ∧
        b.hi.dst.initialized s.mem 4 ((j.val*11+l.val)*1024+k.val)
          (auxTable.transform (readMod (ι := Fin w) (N := 1024) 1811939329
            (Planes.residues a l.val 1811939329) j) k).val := by
  obtain ⟨s,hs,lo,hi⟩ := Ntt.Pair.forward r (source 2013265921 a) (source 1811939329 a)
    (fun m k => main.atZero (word_lt m k) (main_words ha m k))
    (fun m k => aux.tail (word_lt m k) (aux_words ha m k))
  refine ⟨s,hs,fun j l k => ?_⟩
  have x := lo (row j l) k
  have y := hi (row j l) k
  rw [source_row] at x y
  exact ⟨x,y⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Plane
