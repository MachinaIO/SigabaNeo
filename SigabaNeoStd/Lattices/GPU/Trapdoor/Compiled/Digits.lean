import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read
import SigabaNeoStd.Lattices.GPU.Trapdoor.Iteration

/-!
# Two-prime storage for the eleven digit planes

The lane owns one coefficient in each plane. The two output arrays are
contiguous and the two Gram products occupy the next two arrays.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

abbrev Id := Threads 124 1
abbrev Data := ℕ → ℕ → ℤ

def address (i j : ℕ) := i / 1024 * 11264 + i % 1024 + 1024*j
def position (k : ℕ) := k / 11264 * 1024 + k % 1024
def plane (k : ℕ) := k % 11264 / 1024

def values (a : Data) (k : ℕ) :=
  let i := k % 349184
  residue (a (position i) (plane i)) (if k < 349184 then 2013265921 else 1811939329)

def cells (work : Buffer) (i j : ℕ) (l : Loc) :=
  work.field 4 (address i j) l ∨ work.field 4 (address i j+349184) l

def span (work : Buffer) (i n : ℕ) (l : Loc) := ∃ j < n, cells work i j l
def writes (work : Buffer) (t : Id) := span work (index t) 11

variable {i j k : ℕ} {work : Buffer} {a : Data}

theorem span_zero (work : Buffer) (i : ℕ) : span work i 0 = blank := by
  funext l
  simp [span,blank]

theorem span_succ (work : Buffer) (i j : ℕ) :
    span work i (j+1) = fun l => span work i j l ∨ cells work i j l := by
  funext l
  simp only [span,Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left]

theorem address_lt (hi : i < 31744) (hj : j < 11) : address i j < 349184 := by
  unfold address
  omega

theorem position_eq (i : ℕ) (hj : j < 11) : position (address i j) = i := by
  unfold address position
  omega

theorem plane_eq (i : ℕ) (hj : j < 11) : plane (address i j) = j := by
  unfold address plane
  omega

theorem values_low (a : Data) (hi : i < 31744) (hj : j < 11) :
    values a (address i j) = residue (a i j) 2013265921 := by
  have := address_lt hi hj
  simp only [values,Nat.mod_eq_of_lt this,position_eq i hj,plane_eq i hj,ite_eq_left this]

theorem values_high (a : Data) (hi : i < 31744) (hj : j < 11) :
    values a (address i j+349184) = residue (a i j) 1811939329 := by
  simp only [values,Nat.add_mod_right,Nat.mod_eq_of_lt (address_lt hi hj),position_eq i hj,
    plane_eq i hj,ite_eq_right (by omega : ¬address i j+349184 < 349184)]

theorem align (hi : i < 31744) :
    low32 (low32 (shrw 32 (u i) 10 * 11264) ||| low32 (u i &&& 1023)) =
      u (address i 0) := by
  have h : i < 2^32 := by omega
  have shr : shrw 32 (u i) 10 = u (i/1024) := by
    rw [shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow]
    rfl
  have rem : low32 (u i &&& 1023) = u (i%1024) := by
    rw [low32,UInt64.toNat_and,toNat_ofNat_lt (by omega)]
    change u ((i &&& 2^10-1) % 2^32) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  rw [shr,rem]
  change low32 (low32 (u (i/1024) * u 11264) ||| _) = _
  rw [← UInt64.ofNat_mul,low32_ofNat (by omega),low32,UInt64.toNat_or,
    toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  rw [show i/1024 * 11264 = 2^10 * (i / 1024 * 11) by omega,
    ← Nat.two_pow_add_eq_or_of_lt (by omega : i%1024 < 2^10),Nat.mod_eq_of_lt (by omega)]
  unfold address
  congr 1
  omega

theorem unique (t u : Id) (l : Loc) (ht : writes work t l) (hu : writes work u l) :
    t = u := by
  obtain ⟨j,hj,x⟩ := ht
  obtain ⟨k,hk,y⟩ := hu
  have lt := address_lt (index_bound (by decide) t) hj
  have lu := address_lt (index_bound (by decide) u) hk
  have eq : address (index t) j = address (index u) k := by
    rcases x with x|x <;> rcases y with y|y <;> have := Buffer.unique x y <;> omega
  have hr := row_bound (by decide) t
  have hr' := row_bound (by decide) u
  exact lane_unique ((position_eq _ hj).symm.trans ((congrArg position eq).trans
    (position_eq _ hk))) (by omega)

theorem bound (x : ℤ) (p : ℕ) : residue x p < 2^32 := by
  unfold residue u32
  split <;> omega

theorem digits {P : Machine Id} {z : State Id}
    (out : Output P (writes work) (work.image 4 (values a)) z)
    (hi : i < 31744) (hj : j < 11) :
    work.initialized z.mem 4 (address i j) (residue (a i j) 2013265921) ∧
    work.initialized z.mem 4 (address i j+349184) (residue (a i j) 1811939329) := by
  obtain ⟨t,rfl⟩ := covers (x := 124) hi
  rw [← values_low a hi hj,← values_high a hi hj]
  constructor
  · exact out.read (by rw [values_low a hi hj];exact bound _ _)
      ⟨t,fun l hl => ⟨j,hj,.inl hl⟩⟩
  · exact out.read (by rw [values_high a hi hj];exact bound _ _)
      ⟨t,fun l hl => ⟨j,hj,.inr hl⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
