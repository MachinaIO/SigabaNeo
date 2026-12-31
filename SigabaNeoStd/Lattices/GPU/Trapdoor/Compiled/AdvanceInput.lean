import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Pair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reconstruct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Slices
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceKernel

/-!
# Workspace separation and carry invariant in advance_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

namespace Advance

structure Products where
  main : ℕ → ℕ → ZMod 2013265921
  aux : ℕ → ℕ → ZMod 1811939329

def Products.coeff (f : Products) (i j : ℕ) :=
  recover (f.main i j).val (f.aux i j).val

def Products.next (f : Products) : Data := fun i => Planes.stored (f.coeff i)

def launch (w : ℕ) (work : Buffer) (heap : List Alloc) := grid (4*w) 1 [work.addr] heap
abbrev machine (base w : ℕ) (work : Buffer) (heap : List Alloc) := (launch w work heap).prog (kernel base w)

def reads (base w : ℕ) (work : Buffer) (l : Loc) := work.outside l ∨ ∃ k ≥ (2*pitch base w), work.field 4 k l

structure Input (base w : ℕ) (work : Buffer) (heap : List Alloc) (f : Products) : Prop where
  width : w ≤ 60
  admit : (launch w work heap).Admits (kernel base w)
  fits : work.Fits heap (4*(4*pitch base w))
  data : ∀ i < w*1024, ∀ j < 11, let M := (machine base w work heap).init
    work.initialized M 4 (address i j+(2*pitch base w)) (f.main i j).val ∧
    work.initialized M 4 (address i j+(3*pitch base w)) (f.aux i j).val

variable {base w : ℕ} {work : Buffer} {heap : List Alloc} {f : Products} {i j n : ℕ}

theorem free (hi : i < w*1024) (hn : n ≤ 11) (l : Loc) (h : span base w work i n l) : ¬reads base w work l := by
  obtain ⟨k,hk,x⟩ := h
  have := address_pitch base hi (show k < 11 by omega)
  rintro (ho|⟨d,hd,hf⟩)
  · exact x.elim Buffer.apart Buffer.apart ho
  · rcases x with x|x <;> have := Buffer.unique x hf <;> omega

theorem acc_lt (f : Products) (i j : ℕ) : |Planes.acc (f.coeff i) j| < 2^63 := by
  have hb (k : ℕ) : |Planes.input (f.coeff i) k| < 2^62 := by
    unfold Planes.input
    split
    · exact (recover_range (a := (f.main i k).val) (ZMod.val_lt _) _).2
    · decide
  induction j with
  | zero => exact lt_trans (hb 0) (by decide)
  | succ j ih =>
    have he := hb (j+1)
    rw [abs_lt] at ih he
    rw [Planes.acc,abs_lt]
    omega

def loadsAt (base : ℕ) (P : Machine (Id w)) (t : Id w) (work : Buffer) (f : Products) (j : ℕ)
    (a b : UInt64) :=
  Load (P.env t) (reads base w work) P.init (.sp .global) 4 a.toNat (u (f.main (index t) j).val).toNat ∧
  Load (P.env t) (reads base w work) P.init (.sp .global) 4 b.toNat (u (f.aux (index t) j).val).toNat

theorem loads (h : Input base w work heap f) (t : Id w) (hj : j < 11) {a b : UInt64}
    (ha : addPtr work.addr (4*(address (index t) j+(2*pitch base w))) = a)
    (hb : addPtr work.addr (4*(address (index t) j+(3*pitch base w))) = b) :
    loadsAt base (machine base w work heap) t work f j a b := by
  have hi : index t < w*1024 := WorkLayout.index_lt t
  have hm := address_pitch base hi hj
  obtain ⟨low,high⟩ := h.data _ hi j hj
  have lim (k : ℕ) (hk : k < pitch base w) (d : ℕ) (hd : d ≤ (3*pitch base w)) :
      4*(k+d)+4 ≤ 4*(4*pitch base w) := by omega
  have src (d : ℕ) (hd : (2*pitch base w) ≤ d) (l : Loc) (e : work.field 4 (address (index t) j+d) l) :
      reads base w work l := .inr ⟨_,le_trans hd (Nat.le_add_left _ _),e⟩
  have x := Buffer.load h.fits h.admit rfl (.inl rfl) (lim _ hm _ (by omega)) t
    (src (2*pitch base w) le_rfl) low
  have y := Buffer.load h.fits h.admit rfl (.inl rfl) (lim _ hm _ (by omega)) t
    (src (3*pitch base w) (by omega)) high
  rw [ha] at x
  rw [hb] at y
  unfold loadsAt
  rw [toNat_ofNat_lt ((ZMod.val_lt _).trans (by decide)),
    toNat_ofNat_lt ((ZMod.val_lt _).trans (by decide))]
  exact ⟨x,y⟩

theorem offset {k d : ℕ} (hk : k < 675840) (work : Buffer) :
    addPtr work.addr (4*(k+d)) = ptr work (u k) + u (4*d) := by
  rw [addPtr,ptr,stride (by omega) (by decide),Nat.mul_add,
    show u (4*k+4*d) = u (4*k)+u (4*d) from UInt64.ofNat_add _ _,UInt64.add_assoc]

theorem signed_coeff (f : Products) (i j : ℕ) :
    signed (combine (u (f.main i j).val) (u (f.aux i j).val)) = word64 (f.coeff i j) :=
  signed_eq (ZMod.val_lt _) (ZMod.val_lt _)

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
