import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Inverse

/-!
# The two decoded NTT grids agree with the NAND transforms
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

open SigabaNeo.Fixed.Unsigned (Context U64)
open Cslib (Negacyclic)

noncomputable section

/-- Row `j` interpreted as the packed, little-endian output of a circuit. -/
def rowBits (v : Buffer) (j : ℕ) (M : Mem) (a : BitVec (32*1024)) :=
  ∀ i < 1024, v.initialized M 4 (j*1024+i) (SigabaNeo.Lattices.GPU.word32 a i).toNat

theorem packed_row {p : ℕ} [Fact p.Prime] (t : Table p) {v : Buffer} {j : ℕ} {M : Mem}
    {x y : ℕ → ZMod p} (h : rowWords v j M x) (e : ∀ i < 1024, x i = y i) :
    rowBits v j M (Gates.packed 1024 y) := by
  intro i hi
  have lt : (y i).val < 2^32 := (y i).val_lt.trans (t.small.trans (by decide))
  rw [Gates.packed, word32_packed _ _ hi, low32_ofNat lt, word32 lt, ← e i hi]
  exact h i hi

theorem forward_values {p : ℕ} [Fact p.Prime] (t : Table p)
    (a : Negacyclic (ZMod p) 1024) (i : ℕ) (hi : i < 1024) :
    result t true (fun j => a.coeffs (Fin.ofNat 1024 j)) i =
      t.transform a (Fin.ofNat 1024 i) := by
  rw [show Fin.ofNat 1024 i = ⟨i,hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
  simp only [result, lastValues, middle, iterations, ite_true]
  exact t.descending_transform a ⟨i,hi⟩

theorem inverse_values {p : ℕ} [Fact p.Prime] (t : Table p)
    (a : Negacyclic (ZMod p) 1024) (i : ℕ) (hi : i < 1024) :
    result t false (fun j => t.transform a (Fin.ofNat 1024 j)) i =
      a.coeffs (Fin.ofNat 1024 i) := by
  have e := t.ascending_restore (t.transform a) ⟨i,hi⟩
  rw [t.restore_transform] at e
  rw [show Fin.ofNat 1024 i = ⟨i,hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
  simp only [result, lastValues, middle, iterations, Bool.false_eq_true, ite_false]
  exact e

variable {C : Context} {r : C.Input} {rows count packed : ℕ} {heap : List Alloc}
  {b : Group rows count → Ports} {p : Group rows count → ℕ} [∀ c, Fact (p c).Prime]
  {tab : ∀ c, Table (p c)} {a : ∀ c, Negacyclic (ZMod (p c)) 1024}

/-- Each CTA transforms one polynomial of one prime. The same statement
allows a distinct destination and overwriting the source row in place. -/
theorem forward {v : Group rows count → Fin 1024 → U64 C} (sep : Separate b true)
    (h : ∀ c, Input packed heap true c (b c) (tab c) (fun j => (a c).coeffs (Fin.ofNat 1024 j)))
    (wire : ∀ c i, Gates.Holds r (v c i) ((a c).coeffs i)) :
    let launchGrid := launch rows count packed heap
    ∃ d, decodeEntry ntt_forwardArt = some d ∧ ∃ z, Result (launchGrid.prog d) z ∧
      (∀ c, rowBits (b c).dst (poly c) z.mem ((Gates.transform (tab c) (v c)).bits r)) ∧
      (∀ l, (¬∃ c, writes (b c) c (poly c) l) → z.mem l = (launchGrid.prog d).init l) := by
  intro launchGrid
  obtain ⟨z,hz,out,frame⟩ := execute sep h
  refine ⟨_,ntt_forward_ptx_decoded,z,hz,fun c => ?_,frame⟩
  rw [Gates.transform_eq (tab c) (wire c), Gates.tile]
  exact packed_row (tab c) (out c) (forward_values (tab c) (a c))

/-- For a tile encoding the spectrum of `a`, the inverse grid writes
the same coefficients as the inverse circuit. -/
theorem inverse {v : Group rows count → Gates.Tile C} (sep : Separate b false)
    (h : ∀ c, Input packed heap false c (b c) (tab c)
      (fun j => (tab c).transform (a c) (Fin.ofNat 1024 j)))
    (wire : ∀ c, (v c).bits r = Gates.tile (tab c) (a c)) :
    let launchGrid := launch rows count packed heap
    ∃ d, decodeEntry ntt_inverseArt = some d ∧ ∃ z, Result (launchGrid.prog d) z ∧
      (∀ c, rowBits (b c).dst (poly c) z.mem ((Gates.inverseTile (tab c) (v c)).bits r)) ∧
      (∀ l, (¬∃ c, writes (b c) c (poly c) l) → z.mem l = (launchGrid.prog d).init l) := by
  intro launchGrid
  obtain ⟨z,hz,out,frame⟩ := execute sep h
  refine ⟨_,ntt_inverse_ptx_decoded,z,hz,fun c => ?_,frame⟩
  rw [Gates.inverseTile_eq (tab c) (wire c), Gates.coefficients]
  exact packed_row (tab c) (out c) (inverse_values (tab c) (a c))

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
