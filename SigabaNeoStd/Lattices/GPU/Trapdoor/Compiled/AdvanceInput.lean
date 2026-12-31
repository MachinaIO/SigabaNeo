import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Pair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reconstruct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Slices
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeAdvance

/-!
# Workspace separation and carry invariant in advance_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Advance

structure Products where
  main : ℕ → ℕ → ZMod 2013265921
  aux : ℕ → ℕ → ZMod 1811939329

def Products.coeff (f : Products) (i j : ℕ) :=
  recover (f.main i j).val (f.aux i j).val

def Products.next (f : Products) : Data := fun i => Planes.stored (f.coeff i)

def launch (work : Buffer) (heap : List Alloc) := grid 124 1 [work.addr] heap
abbrev machine (work : Buffer) (heap : List Alloc) := (launch work heap).prog advance_kernel

def reads (work : Buffer) (l : Loc) := work.outside l ∨ ∃ k ≥ 698368, work.field 4 k l

structure Input (work : Buffer) (heap : List Alloc) (f : Products) : Prop where
  admit : (launch work heap).Admits advance_kernel
  fits : work.Fits heap (4*1396736)
  data : ∀ i < 31744, ∀ j < 11, let M := (machine work heap).init
    work.initialized M 4 (address i j+698368) (f.main i j).val ∧
    work.initialized M 4 (address i j+1047552) (f.aux i j).val

variable {work : Buffer} {heap : List Alloc} {f : Products} {i j n : ℕ}

theorem free (hi : i < 31744) (hn : n ≤ 11) (l : Loc) (h : span work i n l) : ¬reads work l := by
  obtain ⟨k,hk,x⟩ := h
  have := address_lt hi (show k < 11 by omega)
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

def loadsAt (P : Machine Id) (t : Id) (work : Buffer) (f : Products) (j : ℕ)
    (a b : UInt64) :=
  Load (P.env t) (reads work) P.init (.sp .global) 4 a.toNat (u (f.main (index t) j).val).toNat ∧
  Load (P.env t) (reads work) P.init (.sp .global) 4 b.toNat (u (f.aux (index t) j).val).toNat

theorem loads (h : Input work heap f) (t : Id) (hj : j < 11) {a b : UInt64}
    (ha : addPtr work.addr (4*(address (index t) j+698368)) = a)
    (hb : addPtr work.addr (4*(address (index t) j+1047552)) = b) :
    loadsAt (machine work heap) t work f j a b := by
  have hi : index t < 31744 := index_bound (by decide) t
  have hm := address_lt hi hj
  obtain ⟨low,high⟩ := h.data _ hi j hj
  have lim (k : ℕ) (hk : k < 349184) (d : ℕ) (hd : d ≤ 1047552) :
      4*(k+d)+4 ≤ 4*1396736 := by omega
  have src (d : ℕ) (hd : 698368 ≤ d) (l : Loc) (e : work.field 4 (address (index t) j+d) l) :
      reads work l := .inr ⟨_,le_trans hd (Nat.le_add_left _ _),e⟩
  have x := Buffer.load h.fits h.admit rfl (.inl rfl) (lim _ hm _ (by decide)) t
    (src 698368 le_rfl) low
  have y := Buffer.load h.fits h.admit rfl (.inl rfl) (lim _ hm _ (by decide)) t
    (src 1047552 (by decide)) high
  rw [ha] at x
  rw [hb] at y
  unfold loadsAt
  rw [toNat_ofNat_lt ((ZMod.val_lt _).trans (by decide)),
    toNat_ofNat_lt ((ZMod.val_lt _).trans (by decide))]
  exact ⟨x,y⟩

theorem offset {k d : ℕ} (hk : k < 349184) (work : Buffer) :
    addPtr work.addr (4*(k+d)) = ptr work (u k) + u (4*d) := by
  rw [addPtr,ptr,stride (by omega) (by decide),Nat.mul_add,
    show u (4*k+4*d) = u (4*k)+u (4*d) from UInt64.ofNat_add _ _,UInt64.add_assoc]

theorem signed_coeff (f : Products) (i j : ℕ) :
    signed (combine (u (f.main i j).val) (u (f.aux i j).val)) = word64 (f.coeff i j) :=
  signed_eq (ZMod.val_lt _) (ZMod.val_lt _)

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
