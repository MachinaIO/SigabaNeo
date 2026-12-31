import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttRows

/-!
# Two-limb NTT grids on the memory shared with neighbouring launches

One launch transforms `rows` polynomials of the main prime (limb zero)
and `rows` polynomials of the auxiliary prime (limb one).
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

open Cslib (Negacyclic)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

/-- A launch over `rows` polynomials of each of the two primes. Blocks of
limb zero receive `lo`, blocks of limb one receive `hi`. -/
structure Pair (rows : ℕ) where
  packed : ℕ
  heap : List Alloc
  lo : Ports
  hi : Ports

namespace Pair

variable {n : ℕ} {b : Pair n} {f : Bool}

/-- Memory before the first step of the launch. -/
abbrev start (b : Pair n) (f : Bool) : Mem := (machine n 2 b.packed b.heap f).init

/-- The ports of a block, selected by its limb. -/
def ports (b : Pair n) (c : Group n 2) : Ports := if limb c = 0 then b.lo else b.hi

/-- Launch geometry, port assignment and separation of the buffers. -/
structure Layout (b : Pair n) (f : Bool) : Prop where
  admit : (launch n 2 b.packed b.heap).Admits (kernel f)
  loFields : Fields f b.packed 0 2013265921 b.lo
  hiFields : Fields f b.packed 1 1811939329 b.hi
  loPlaced : Placed b.heap n b.lo f
  hiPlaced : Placed b.heap n b.hi f
  separate : Separate b.ports f

/-- Everything `Input` requires except the source values. -/
structure Ready (b : Pair n) (f : Bool) : Prop extends Layout b f where
  loRoots : Roots b.lo f mainTable (b.start f)
  hiRoots : Roots b.hi f auxTable (b.start f)

private def prime : ℕ → ℕ
  | 0 => 2013265921
  | _+1 => 1811939329

private instance : ∀ z, Fact (prime z).Prime
  | 0 => inferInstanceAs (Fact (Nat.Prime 2013265921))
  | _+1 => inferInstanceAs (Fact (Nat.Prime 1811939329))

private def table : ∀ z, Table (prime z)
  | 0 => mainTable
  | _+1 => auxTable

private def vals (x : Fin n → ℕ → ZMod 2013265921) (y : Fin n → ℕ → ZMod 1811939329) :
    ∀ z, Fin n → ℕ → ZMod (prime z)
  | 0 => x
  | _+1 => y

private theorem run (r : b.Ready f) (x : Fin n → ℕ → ZMod 2013265921)
    (y : Fin n → ℕ → ZMod 1811939329)
    (hx : ∀ j : Fin n, rowWords b.lo.src j.val (b.start f) (x j))
    (hy : ∀ j : Fin n, rowWords b.hi.src j.val (b.start f) (y j)) :
    ∃ s, Result (machine n 2 b.packed b.heap f) s ∧
      (∀ j : Fin n, rowWords b.lo.dst j.val s.mem (result mainTable f (x j))) ∧
      (∀ j : Fin n, rowWords b.hi.dst j.val s.mem (result auxTable f (y j))) := by
  have input (c : Group n 2) : ∀ z, z = limb c →
      Input b.packed b.heap f c (b.ports c) (table z) (vals x y z ⟨poly c,poly_lt c⟩) := by
    have two := limb_lt c
    rintro (_|_|z) e
    · rw [show b.ports c = b.lo by rw [ports,← e]; rfl]
      exact ⟨r.admit,by decide,e ▸ r.loFields,r.loPlaced,r.loRoots,hx ⟨poly c,poly_lt c⟩⟩
    · rw [show b.ports c = b.hi by rw [ports,← e]; rfl]
      exact ⟨r.admit,by decide,e ▸ r.hiFields,r.hiPlaced,r.hiRoots,hy ⟨poly c,poly_lt c⟩⟩
    · omega
  obtain ⟨s,hs,out,-⟩ := execute (tab := fun c => table (limb c))
    (x := fun c => vals x y (limb c) ⟨poly c,poly_lt c⟩) r.separate fun c => input c _ rfl
  have gen (c : Group n 2) : ∀ z, limb c = z → ∀ j : Fin n, poly c = j.val →
      rowWords (b.ports c).dst j.val s.mem (result (table z) f (vals x y z j)) := by
    rintro _ rfl j e
    obtain rfl : j = ⟨poly c,poly_lt c⟩ := Fin.ext e.symm
    exact out c
  refine ⟨s,hs,fun j => ?_,fun j => ?_⟩
  · have l : limb (⟨j.val,by have := j.isLt; omega⟩ : Group n 2) = 0 := by
      change j.val / (1*n) = 0
      exact Nat.div_eq_of_lt (by have := j.isLt; omega)
    have e := gen _ 0 l j (Nat.mod_eq_of_lt j.isLt)
    rwa [show b.ports _ = b.lo by rw [ports,l]; rfl] at e
  · have l : limb (⟨n+j.val,by have := j.isLt; omega⟩ : Group n 2) = 1 := by
      change (n+j.val) / (1*n) = 1
      exact Nat.div_eq_of_lt_le (by omega) (by have := j.isLt; omega)
    have e := gen _ 1 l j (by
      change (n+j.val) % n = j.val
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt])
    rwa [show b.ports _ = b.hi by rw [ports,l]; rfl] at e

private theorem index {i : ℕ} (hi : i < 1024) : Fin.ofNat 1024 i = ⟨i,hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

/-- The forward grid writes the transform of every supplied row of both limbs. -/
theorem forward (r : b.Ready true) (x : Fin n → Negacyclic (ZMod 2013265921) 1024)
    (y : Fin n → Negacyclic (ZMod 1811939329) 1024)
    (hx : ∀ (j : Fin n) (i : Fin 1024),
      b.lo.src.initialized (b.start true) 4 (j.val*1024+i.val) ((x j).coeffs i).val)
    (hy : ∀ (j : Fin n) (i : Fin 1024),
      b.hi.src.initialized (b.start true) 4 (j.val*1024+i.val) ((y j).coeffs i).val) :
    ∃ s, Result (machine n 2 b.packed b.heap true) s ∧
      (∀ (j : Fin n) (i : Fin 1024),
        b.lo.dst.initialized s.mem 4 (j.val*1024+i.val) (mainTable.transform (x j) i).val) ∧
      (∀ (j : Fin n) (i : Fin 1024),
        b.hi.dst.initialized s.mem 4 (j.val*1024+i.val) (auxTable.transform (y j) i).val) := by
  obtain ⟨s,hs,lo,hi⟩ := run r (fun j i => (x j).coeffs (Fin.ofNat 1024 i))
    (fun j i => (y j).coeffs (Fin.ofNat 1024 i))
    (fun j i hi => by simp only [index hi]; exact hx j ⟨i,hi⟩)
    (fun j i hi => by simp only [index hi]; exact hy j ⟨i,hi⟩)
  refine ⟨s,hs,fun j i => ?_,fun j i => ?_⟩
  · have e := lo j i.val i.isLt
    rwa [forward_values mainTable (x j) i.val i.isLt,index i.isLt] at e
  · have e := hi j i.val i.isLt
    rwa [forward_values auxTable (y j) i.val i.isLt,index i.isLt] at e

private theorem restored {p : ℕ} [Fact p.Prime] (tab : Table p) (x : Fin 1024 → ZMod p)
    (i : Fin 1024) :
    result tab false (fun k => x (Fin.ofNat 1024 k)) i.val = (tab.restore x).coeffs i := by
  simp only [result,lastValues,middle,iterations,Bool.false_eq_true,ite_false]
  exact tab.ascending_restore x i

/-- The inverse grid restores arbitrary spectra of both limbs, not only
images of the forward transform. -/
theorem inverse (r : b.Ready false) (x : Fin n → Fin 1024 → ZMod 2013265921)
    (y : Fin n → Fin 1024 → ZMod 1811939329)
    (hx : ∀ (j : Fin n) (i : Fin 1024),
      b.lo.src.initialized (b.start false) 4 (j.val*1024+i.val) (x j i).val)
    (hy : ∀ (j : Fin n) (i : Fin 1024),
      b.hi.src.initialized (b.start false) 4 (j.val*1024+i.val) (y j i).val) :
    ∃ s, Result (machine n 2 b.packed b.heap false) s ∧
      (∀ (j : Fin n) (i : Fin 1024), b.lo.dst.initialized s.mem 4 (j.val*1024+i.val)
        ((mainTable.restore (x j)).coeffs i).val) ∧
      (∀ (j : Fin n) (i : Fin 1024), b.hi.dst.initialized s.mem 4 (j.val*1024+i.val)
        ((auxTable.restore (y j)).coeffs i).val) := by
  obtain ⟨s,hs,lo,hi⟩ := run r (fun j i => x j (Fin.ofNat 1024 i))
    (fun j i => y j (Fin.ofNat 1024 i))
    (fun j i hi => by simp only [index hi]; exact hx j ⟨i,hi⟩)
    (fun j i hi => by simp only [index hi]; exact hy j ⟨i,hi⟩)
  refine ⟨s,hs,fun j i => ?_,fun j i => ?_⟩
  · have e := lo j i.val i.isLt
    rwa [restored mainTable (x j) i] at e
  · have e := hi j i.val i.isLt
    rwa [restored auxTable (y j) i] at e

end Pair

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
